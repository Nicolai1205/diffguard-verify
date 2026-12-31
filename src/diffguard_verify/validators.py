"""Single choke-point boundary validators used across all four tracks.

Every numeric, string, address, header, and filesystem input passes through
these functions before touching business logic, persistence, or network I/O.
Rejects bools masquerading as ints/floats, NaN/Inf, None, CRLF/control chars,
non-32-byte Solana Base58 pubkeys, dangling symlinks, Windows ADS/device names,
and path-traversal escapes.
"""

from __future__ import annotations

import math
import os
import re
from pathlib import Path
from typing import Any

_EVM_ADDR_RE = re.compile(r"^0x[0-9a-fA-F]{40}$")
_SOL_ADDR_RE = re.compile(r"^[1-9A-HJ-NP-Za-km-z]{32,44}$")
_BASE58_ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
_BASE58_INDEX = {ch: idx for idx, ch in enumerate(_BASE58_ALPHABET)}
_CONTROL_CHARS_RE = re.compile(r"[\x00-\x1f\x7f]")
_CONTROL_CHARS_NO_NEWLINE_RE = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f]")
_WIN_RESERVED_NAMES = frozenset(
    {
        "CON",
        "PRN",
        "AUX",
        "NUL",
        *(f"COM{i}" for i in range(1, 10)),
        *(f"LPT{i}" for i in range(1, 10)),
    }
)


class ValidationError(ValueError):
    """Raised when an untrusted input violates a hard boundary invariant."""


def validate_finite_float(
    value: Any,
    name: str,
    *,
    min_value: float | None = None,
    max_value: float | None = None,
    allow_zero: bool = True,
) -> float:
    """Validate a finite numeric float, strictly rejecting bool, None, NaN, and Inf."""
    if isinstance(value, bool) or value is None or not isinstance(value, (int, float)):
        raise ValidationError(f"{name} must be a real number, got {type(value).__name__}")
    result = float(value)
    if not math.isfinite(result):
        raise ValidationError(f"{name} must be finite, got {value!r}")
    if not allow_zero and result == 0.0:
        raise ValidationError(f"{name} must be non-zero")
    if min_value is not None and result < min_value:
        raise ValidationError(f"{name}={result} is below minimum {min_value}")
    if max_value is not None and result > max_value:
        raise ValidationError(f"{name}={result} exceeds maximum {max_value}")
    return result


def validate_positive_int(
    value: Any,
    name: str,
    *,
    min_value: int = 1,
    max_value: int | None = None,
) -> int:
    """Validate a bounded integer, strictly rejecting bools, floats, None, and strings."""
    if isinstance(value, bool) or not isinstance(value, int):
        raise ValidationError(f"{name} must be an int, got {type(value).__name__}")
    if value < min_value:
        raise ValidationError(f"{name}={value} is below minimum {min_value}")
    if max_value is not None and value > max_value:
        raise ValidationError(f"{name}={value} exceeds maximum {max_value}")
    return value


def validate_probability(value: Any, name: str = "probability") -> float:
    """Validate a closed-interval probability in [0.0, 1.0]."""
    return validate_finite_float(value, name, min_value=0.0, max_value=1.0)


def validate_bps(value: Any, name: str, *, max_bps: float = 10_000.0) -> float:
    """Validate non-negative basis points within [0, max_bps]."""
    return validate_finite_float(value, name, min_value=0.0, max_value=max_bps)


def validate_non_empty_str(
    value: Any,
    name: str,
    *,
    max_len: int = 4096,
    allow_newlines: bool = False,
) -> str:
    """Validate a non-empty string with length and ASCII control-character checks."""
    if not isinstance(value, str):
        raise ValidationError(f"{name} must be a str, got {type(value).__name__}")
    if "\x00" in value:
        raise ValidationError(f"{name} contains a NUL byte")
    stripped = value.strip()
    if not stripped:
        raise ValidationError(f"{name} must be non-empty")
    if len(value) > max_len:
        raise ValidationError(f"{name} length {len(value)} exceeds max_len {max_len}")
    if allow_newlines:
        if _CONTROL_CHARS_NO_NEWLINE_RE.search(value):
            raise ValidationError(f"{name} contains illegal control characters")
    else:
        if _CONTROL_CHARS_RE.search(value):
            raise ValidationError(f"{name} must not contain CR/LF or control characters")
    return stripped


def sanitize_header_value(value: Any, name: str = "header") -> str:
    """Reject CR/LF/control chars and non-ASCII in HTTP header values."""
    if not isinstance(value, str):
        raise ValidationError(f"{name} must be a str, got {type(value).__name__}")
    if "\r" in value or "\n" in value or _CONTROL_CHARS_RE.search(value):
        raise ValidationError(f"{name} contains illegal HTTP header control characters")
    try:
        value.encode("ascii")
    except UnicodeEncodeError as exc:
        raise ValidationError(f"{name} must be pure ASCII for HTTP headers") from exc
    cleaned = value.strip()
    if not cleaned:
        raise ValidationError(f"{name} must be non-empty")
    return cleaned


def validate_evm_address(
    address: Any,
    name: str = "evm_address",
    *,
    allow_zero: bool = False,
) -> str:
    """Validate a 42-char 0x-prefixed hex EVM address (rejects zero address by default)."""
    addr = validate_non_empty_str(address, name, max_len=42)
    if not _EVM_ADDR_RE.match(addr):
        raise ValidationError(f"{name} is not a valid EVM address: {addr!r}")
    if not allow_zero and addr.lower() == "0x" + "0" * 40:
        raise ValidationError(f"{name} must not be the zero address")
    return addr


def _b58decode(encoded: str) -> bytes:
    """Decode Base58 string to exact raw bytes without external packages."""
    num = 0
    for ch in encoded:
        idx = _BASE58_INDEX.get(ch)
        if idx is None:
            raise ValidationError(f"Invalid Base58 character: {ch!r}")
        num = num * 58 + idx
    leading_zeros = 0
    for ch in encoded:
        if ch == "1":
            leading_zeros += 1
        else:
            break
    raw = num.to_bytes((num.bit_length() + 7) // 8, "big") if num else b""
    return (b"\x00" * leading_zeros) + raw


def validate_solana_address(address: Any, name: str = "solana_address") -> str:
    """Validate a Base58 Solana public key decoding to exactly 32 Ed25519 bytes."""
    addr = validate_non_empty_str(address, name, max_len=44)
    if not _SOL_ADDR_RE.match(addr):
        raise ValidationError(f"{name} is not a valid Solana Base58 address: {addr!r}")
    decoded = _b58decode(addr)
    if len(decoded) != 32:
        raise ValidationError(
            f"{name} decoded to {len(decoded)} bytes (expected 32-byte Ed25519 pubkey)"
        )
    return addr


def validate_safe_path(
    base_dir: Path | str,
    rel_path: Any,
    *,
    reject_symlinks: bool = True,
) -> Path:
    """Resolve rel_path strictly inside base_dir; blocks traversal, ADS, devices, & symlinks."""
    if not isinstance(rel_path, str) or not rel_path.strip():
        raise ValidationError("rel_path must be a non-empty string")
    if "\x00" in rel_path or _CONTROL_CHARS_RE.search(rel_path):
        raise ValidationError("rel_path contains illegal control characters")

    normalized = rel_path.replace("\\", "/")
    if normalized.startswith("/") or (len(normalized) >= 2 and normalized[1] == ":"):
        raise ValidationError(f"rel_path must be relative, got {rel_path!r}")

    parts = Path(normalized).parts
    for part in parts:
        if ":" in part:
            raise ValidationError(f"Windows NTFS ADS path component blocked: {part!r}")
        stem = part.split(".", 1)[0].upper()
        if stem in _WIN_RESERVED_NAMES:
            raise ValidationError(f"Reserved Windows device name blocked: {part!r}")

    root = Path(base_dir).resolve()
    if reject_symlinks:
        # Check lexists (catches BOTH live AND dangling/broken symlinks!) before resolve()
        probe = root
        for part in parts:
            probe = probe / part
            if os.path.lexists(probe) and os.path.islink(probe):
                raise ValidationError(f"Symlink component blocked: {probe}")

    candidate = (root / normalized).resolve()
    try:
        candidate.relative_to(root)
    except ValueError as exc:
        raise ValidationError(f"Path traversal blocked: {rel_path!r} escapes {root}") from exc
    return candidate
