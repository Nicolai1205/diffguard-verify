"""Web3 Fresh-Diff & ERC-1967 Proxy Upgrade Watcher (defensive security / SEAL Safe Harbor).

HARD ANTI-BAN INVARIANT:
- This module NEVER submits reports to any external disclosure platform or external API.
- `AUTO_SUBMIT_ENABLED` is permanently `False` and any attempt to call
  `attempt_auto_submit()` raises `AutoSubmitBlockedError`.
- It wakes the human reviewer ONLY when a deterministic high/critical static
  finding is detected or a runnable local Foundry invariant verification
  scaffold has been generated.
"""

from __future__ import annotations

import difflib
import hashlib
import json
import os
import re
import sqlite3
import threading
import urllib.error
import urllib.parse
import urllib.request
from collections.abc import Callable
from dataclasses import dataclass
from datetime import UTC, datetime
from enum import StrEnum
from pathlib import Path
from typing import Any

from diffguard_verify.validators import (
    ValidationError,
    sanitize_header_value,
    validate_evm_address,
    validate_finite_float,
    validate_non_empty_str,
    validate_positive_int,
    validate_probability,
    validate_safe_path,
)

# Permanent hard invariant: automated platform submission is impossible.
AUTO_SUBMIT_ENABLED: bool = False

# keccak256("Upgraded(address)")
ERC1967_UPGRADED_TOPIC = (
    "0xbc7cd75a20ee27fd9adebab32041f755214dbc6bffa90cc0225b39da2e5c2d3b"
)
# bytes32(uint256(keccak256('eip1967.proxy.implementation')) - 1)
ERC1967_IMPLEMENTATION_SLOT = (
    "0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc"
)

# Supported default chain IDs for ERC-1967 monitoring.
EVM_CHAIN_IDS: dict[str, int] = {
    "ethereum": 1,
    "arbitrum": 42161,
    "base": 8453,
    "hyperevm": 999,
}

_TX_HASH_RE = re.compile(r"^0x[0-9a-fA-F]{64}$")
_SAFE_IDENT_RE = re.compile(r"[^A-Za-z0-9_]")
_ENV_VAR_RE = re.compile(r"^[A-Z][A-Z0-9_]{1,63}$")
_GITHUB_SLUG_RE = re.compile(r"^[A-Za-z0-9_.-]{1,100}$")

_ACCESS_OR_REENTRANCY_GUARDS = (
    "onlyOwner",
    "nonReentrant",
    "onlyRole",
    "onlyAdmin",
    "onlyGovernance",
    "onlyGuardian",
    "onlyProxy",
    "whenNotPaused",
    "auth",
    "lock",
    "requiresAuth",
    "restricted",
    "onlyPendingOwner",
    "onlyAuthorized",
    "onlyMinter",
    "onlyOperator",
    "onlyKeeper",
    "onlyTimelock",
    "onlyController",
)

# Modifiers that enforce caller authorization (excludes pure reentrancy/pause guards).
_ACCESS_CONTROL_MODIFIERS = tuple(
    g for g in _ACCESS_OR_REENTRANCY_GUARDS if g not in ("nonReentrant", "whenNotPaused", "lock")
)

_STATE_VAR_RE = re.compile(
    r"^\s*"
    r"(?P<type>"
    r"mapping\s*\(.+\)(?:\[\d*\])*"
    r"|address\s+payable(?:\[\d*\])*"
    r"|[A-Za-z_][A-Za-z0-9_$.]*(?:\[\d*\])*"
    r")"
    r"(?:\s+(?:public|private|internal|override(?:\s*\([^)]*\))?))*"
    r"\s+(?P<name>[A-Za-z_][A-Za-z0-9_]*)\s*(?:=[^;]*)?;\s*$"
)
_NON_STATE_PREFIX_RE = re.compile(
    r"^\s*(?:function|event|error|modifier|struct|enum|using|import|pragma|type|"
    r"contract|abstract|interface|library|constructor|fallback|receive|"
    r"return|emit|revert|require|if|else|for|while|do|unchecked|assembly|delete|try|catch)\b"
)
_LOCAL_DATA_LOC_RE = re.compile(r"\b(?:memory|calldata|storage)\b")
_STATE_VISIBILITY_RE = re.compile(r"\b(?:public|private|internal)\b")
_IMPERATIVE_STMT_RE = re.compile(
    r"^\s*(?:return|emit|revert|require|if|else|for|while|do|unchecked|assembly|delete|try|catch)\b"
)
_ERC7201_ANNOTATION_RE = re.compile(
    r"@custom:storage-location\s+erc7201:([A-Za-z0-9_.:/-]+)"
)
_CONTRACT_HEADER_RE = re.compile(
    r"\b(?P<kind>abstract\s+contract|contract|interface|library)\s+"
    r"(?P<name>[A-Za-z_][A-Za-z0-9_]*)\b"
)
_STRUCT_HEADER_RE = re.compile(r"\bstruct\s+(?P<name>[A-Za-z_][A-Za-z0-9_]*)\s*\{")
_FUNCTION_SIG_RE = re.compile(
    r"\bfunction\s+(?P<name>[A-Za-z_][A-Za-z0-9_]*)\s*\((?P<params>[^)]*)\)(?P<tail>[^{;]*)"
)
_ERC4626_FN_RE = re.compile(
    r"\bfunction\s+(?:convertToShares|convertToAssets|previewDeposit|previewMint|"
    r"previewWithdraw|previewRedeem|deposit|mint|withdraw|redeem)\b"
)
_DIV_BEFORE_MUL_RE = re.compile(
    r"(?:\([A-Za-z0-9_.\s+\-]+\s*/\s*[A-Za-z0-9_.\s+\-]+\)"
    r"|[A-Za-z_][A-Za-z0-9_().]*\s*/\s*[A-Za-z0-9_().]+)"
    r"\s*\*\s*[A-Za-z0-9_().]+"
)
_ASSEMBLY_BLOCK_RE = re.compile(
    r"\bassembly\b(?:\s*\"[^\"]*\")?(?:\s*\([^)]*\))?\s*\{"
)
_SENDER_EXPR = r"(?:msg\.sender|_msgSender\s*\(\s*\))"
_REMOVED_SENDER_GUARD_RE = re.compile(
    rf"\b(?:_checkOwner|_checkRole|_checkAuthorized|_nonReentrantBefore)\s*\("
    rf"|\brequire\s*\([^;]*{_SENDER_EXPR}"
    rf"|\bif\s*\([^;]*(?:{_SENDER_EXPR}\s*(?:!=|==)|(?:!=|==)\s*{_SENDER_EXPR})"
)


class AutoSubmitBlockedError(PermissionError):
    """Raised whenever any caller attempts to trigger automated advisory submission."""


class Severity(StrEnum):
    """Severity rating for deterministic Solidity static findings."""

    CRITICAL = "critical"
    HIGH = "high"
    MEDIUM = "medium"
    LOW = "low"
    INFO = "info"


class FindingClass(StrEnum):
    """High-signal deterministic smart-contract bug classes."""

    STORAGE_SLOT_COLLISION = "storage_slot_collision"
    MISSING_INITIALIZER = "missing_initializer"
    UNPROTECTED_DELEGATECALL = "unprotected_delegatecall"
    UNPROTECTED_SELFDESTRUCT = "unprotected_selfdestruct"
    REMOVED_ACCESS_OR_REENTRANCY_GUARD = "removed_access_or_reentrancy_guard"
    ERC4626_ROUNDING_OR_INFLATION = "erc4626_rounding_or_inflation"
    DIVISION_BEFORE_MULTIPLICATION = "division_before_multiplication"


@dataclass(frozen=True)
class ProxyUpgradeEvent:
    """Validated ERC-1967 proxy `Upgraded(address)` event payload."""

    proxy_address: str
    new_implementation: str
    block_number: int
    tx_hash: str
    chain_id: int = 1
    old_implementation: str | None = None

    def __post_init__(self) -> None:
        validate_evm_address(self.proxy_address, "proxy_address")
        validate_evm_address(self.new_implementation, "new_implementation")
        validate_positive_int(self.block_number, "block_number")
        validate_positive_int(self.chain_id, "chain_id")
        tx = validate_non_empty_str(self.tx_hash, "tx_hash", max_len=66)
        if not _TX_HASH_RE.match(tx):
            raise ValidationError(f"tx_hash must be 0x + 64 hex chars, got {tx!r}")
        if self.old_implementation is not None:
            validate_evm_address(self.old_implementation, "old_implementation")


@dataclass(frozen=True)
class SolidityFinding:
    """Single deterministic finding detected in a Solidity diff or proxy upgrade."""

    finding_class: FindingClass
    severity: Severity
    title: str
    description: str
    line_snippet: str
    confidence: float
    remediation_hint: str

    def __post_init__(self) -> None:
        validate_non_empty_str(self.title, "finding.title", max_len=256)
        validate_non_empty_str(
            self.description,
            "finding.description",
            max_len=4096,
            allow_newlines=True,
        )
        validate_non_empty_str(
            self.line_snippet,
            "finding.line_snippet",
            max_len=1024,
            allow_newlines=True,
        )
        validate_probability(self.confidence, "finding.confidence")
        validate_non_empty_str(
            self.remediation_hint,
            "finding.remediation_hint",
            max_len=1024,
            allow_newlines=True,
        )


@dataclass(frozen=True)
class DiffAnalysisReport:
    """Structured analysis outcome from `Web3DiffWatcher`."""

    target_name: str
    findings: tuple[SolidityFinding, ...]
    wake_human: bool
    summary: str
    contract_address: str | None = None
    block_number: int | None = None
    auto_submit_allowed: bool = False
    flagged_signatures: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        validate_non_empty_str(self.target_name, "target_name", max_len=128)
        validate_non_empty_str(self.summary, "summary", max_len=2048, allow_newlines=True)
        if self.contract_address is not None:
            validate_evm_address(self.contract_address, "contract_address")
        if self.block_number is not None:
            validate_positive_int(self.block_number, "block_number")
        if self.auto_submit_allowed is not False:
            raise AutoSubmitBlockedError(
                "Hard anti-ban invariant violated: auto_submit_allowed must always be False"
            )

    @property
    def high_or_critical_count(self) -> int:
        return sum(
            1 for f in self.findings if f.severity in (Severity.CRITICAL, Severity.HIGH)
        )


@dataclass(frozen=True)
class FoundryScaffold:
    """Generated local Foundry fork invariant-verification test scaffold."""

    relative_path: str
    contract_name: str
    solidity_source: str
    forge_command: str
    written_path: Path | None = None
    auto_submit_allowed: bool = False

    def __post_init__(self) -> None:
        if self.auto_submit_allowed is not False:
            raise AutoSubmitBlockedError(
                "Hard anti-ban invariant violated: auto_submit_allowed must always be False"
            )


@dataclass(frozen=True)
class GitHubPollResult:
    """Structured result of a single GitHub repository commit-diff poll."""

    repo: str
    status: str
    new_commits_checked: int
    reports: tuple[DiffAnalysisReport, ...]
    etag: str = ""
    rate_limit_remaining: int | None = None
    latest_sha: str | None = None


def _parse_block_number(raw: Any) -> int:
    if isinstance(raw, bool):
        raise ValidationError("blockNumber must not be bool")
    if isinstance(raw, int):
        return validate_positive_int(raw, "blockNumber")
    if isinstance(raw, str):
        cleaned = validate_non_empty_str(raw, "blockNumber", max_len=66)
        try:
            parsed = int(cleaned, 16) if cleaned.lower().startswith("0x") else int(cleaned, 10)
        except ValueError as exc:
            raise ValidationError(f"Invalid blockNumber: {raw!r}") from exc
        return validate_positive_int(parsed, "blockNumber")
    raise ValidationError(f"Unsupported blockNumber type: {type(raw).__name__}")


def _extract_address_from_word(
    word: Any, field_name: str, *, allow_zero: bool = False
) -> str:
    raw = validate_non_empty_str(word, field_name, max_len=66)
    if not raw.lower().startswith("0x"):
        raise ValidationError(f"{field_name} must be 0x-prefixed hex")
    hex_body = raw[2:]
    if len(hex_body) < 40 or not re.fullmatch(r"[0-9a-fA-F]+", hex_body):
        raise ValidationError(f"{field_name} is not valid hex word: {raw!r}")
    addr = "0x" + hex_body[-40:]
    return validate_evm_address(addr, field_name, allow_zero=allow_zero)


def parse_erc1967_upgraded_log(
    log: dict[str, Any],
    *,
    chain_id: int = 1,
    old_implementation: str | None = None,
) -> ProxyUpgradeEvent:
    """Decode and validate an Ethereum RPC log for ERC-1967 `Upgraded(address)`."""
    if not isinstance(log, dict):
        raise ValidationError("log must be a dict")
    topics = log.get("topics")
    if not isinstance(topics, list) or not topics:
        raise ValidationError("log.topics must be a non-empty list")

    topic0 = validate_non_empty_str(topics[0], "topics[0]", max_len=66).lower()
    if topic0 != ERC1967_UPGRADED_TOPIC:
        raise ValidationError(
            f"Unexpected event topic0: {topic0!r} (expected ERC-1967 Upgraded topic)"
        )

    proxy_address = validate_evm_address(log.get("address"), "log.address")
    if len(topics) >= 2:
        new_impl = _extract_address_from_word(topics[1], "topics[1]")
    else:
        new_impl = _extract_address_from_word(log.get("data"), "log.data")

    block_number = _parse_block_number(log.get("blockNumber"))
    tx_hash = validate_non_empty_str(log.get("transactionHash"), "transactionHash", max_len=66)
    return ProxyUpgradeEvent(
        proxy_address=proxy_address,
        new_implementation=new_impl,
        block_number=block_number,
        tx_hash=tx_hash,
        chain_id=chain_id,
        old_implementation=old_implementation,
    )


# ---------------------------------------------------------------------------
# String-literal & comment-aware Solidity tokenizer & structural extractors
# ---------------------------------------------------------------------------


def _mask_strings_and_comments(code: str) -> str:
    """Mask Solidity strings (`"..."`, `'...'`) and comments (`//`, `/* */`) in one pass.

    Preserves exact string length and newline positions (1:1 character index alignment)
    so brace-depth tracking and regex scans never trigger on string contents (e.g.
    `string s = "}"`) or multi-line comments while still allowing slices into the
    original source.
    """
    out: list[str] = []
    n = len(code)
    i = 0
    while i < n:
        ch = code[i]
        nxt = code[i + 1] if i + 1 < n else ""

        # Single-line comment: // ...
        if ch == "/" and nxt == "/":
            out.append("  ")
            i += 2
            while i < n and code[i] != "\n":
                out.append(" ")
                i += 1
            continue

        # Block comment: /* ... */
        if ch == "/" and nxt == "*":
            out.append("  ")
            i += 2
            while i < n:
                if code[i] == "*" and i + 1 < n and code[i + 1] == "/":
                    out.append("  ")
                    i += 2
                    break
                out.append("\n" if code[i] == "\n" else " ")
                i += 1
            continue

        # Double- or single-quoted string literal
        if ch in ('"', "'"):
            quote = ch
            out.append(quote)
            i += 1
            while i < n:
                c = code[i]
                if c == "\\" and i + 1 < n:
                    out.append(" ")
                    out.append("\n" if code[i + 1] == "\n" else " ")
                    i += 2
                    continue
                if c == quote:
                    out.append(quote)
                    i += 1
                    break
                out.append("\n" if c == "\n" else " ")
                i += 1
            continue

        out.append(ch)
        i += 1
    return "".join(out)


def _strip_line_comments(code: str) -> str:
    """Backward-compatible wrapper returning comment- and string-masked Solidity text."""
    return _mask_strings_and_comments(code)


def _find_matching_brace(masked: str, open_brace_idx: int) -> int:
    """Return index of matching `}` for `masked[open_brace_idx] == '{'`, or `len(masked) - 1`."""
    depth = 0
    for idx in range(open_brace_idx, len(masked)):
        ch = masked[idx]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return idx
    return len(masked) - 1


@dataclass(frozen=True)
class _ContractBlock:
    kind: str  # "contract" | "abstract contract" | "interface" | "library"
    name: str
    open_brace_idx: int
    close_brace_idx: int


def _extract_contract_blocks(masked: str) -> list[_ContractBlock]:
    """Locate top-level contract/abstract contract/interface/library brace-balanced spans."""
    blocks: list[_ContractBlock] = []
    n = len(masked)
    i = 0
    depth = 0
    while i < n:
        ch = masked[i]
        if ch == "{":
            depth += 1
            i += 1
            continue
        if ch == "}":
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            m = _CONTRACT_HEADER_RE.match(masked, i)
            if m:
                kind = " ".join(m.group("kind").split())
                name = m.group("name")
                brace_pos = masked.find("{", m.end())
                semi_pos = masked.find(";", m.end())
                if brace_pos != -1 and (semi_pos == -1 or brace_pos < semi_pos):
                    close_pos = _find_matching_brace(masked, brace_pos)
                    blocks.append(
                        _ContractBlock(
                            kind=kind,
                            name=name,
                            open_brace_idx=brace_pos,
                            close_brace_idx=close_pos,
                        )
                    )
                    i = close_pos + 1
                    continue
        i += 1
    return blocks


def _parse_storage_stmt(stmt: str) -> tuple[str, str] | None:
    """Parse a single normalized statement into `(type_str, var_name)` if it is a storage slot."""
    norm = " ".join(stmt.split()).strip()
    if not norm or _NON_STATE_PREFIX_RE.match(norm):
        return None
    if re.search(r"\b(?:constant|immutable)\b", norm):
        return None
    if _LOCAL_DATA_LOC_RE.search(norm):
        return None
    match = _STATE_VAR_RE.match(norm)
    if not match:
        return None
    norm_type = re.sub(r"\s+", " ", match.group("type").strip())
    return (norm_type, match.group("name"))


def _extract_statements_at_block_top(masked: str, start_idx: int, end_idx: int) -> list[str]:
    """Extract top-level `;`-terminated statements directly inside `{ ... }` (depth == 0)."""
    stmts: list[str] = []
    buf: list[str] = []
    depth = 0
    for idx in range(start_idx, end_idx):
        ch = masked[idx]
        if ch == "{":
            if depth == 0:
                buf.clear()
            depth += 1
        elif ch == "}":
            depth = max(0, depth - 1)
        elif depth == 0:
            buf.append(ch)
            if ch == ";":
                stmts.append("".join(buf))
                buf.clear()
    return stmts


def _extract_scoped_storage_layouts(
    solidity_source: str,
) -> tuple[dict[str, list[tuple[str, str]]], dict[str, list[tuple[str, str]]]]:
    """Extract per-contract storage layouts AND ERC-7201 namespaced struct layouts.

    Returns `(contract_layouts, erc7201_layouts)` where:
    - `contract_layouts`: `dict[contract_name, list[(norm_type, var_name)]]`
      (never merges separate contracts into one flat list; skips `interface`/`library`).
    - `erc7201_layouts`: `dict[namespace_id, list[(norm_type, field_name)]]`
      supporting `@custom:storage-location erc7201:...` structs at both depth 1 and depth 2!
    """
    masked = _mask_strings_and_comments(solidity_source)
    contract_layouts: dict[str, list[tuple[str, str]]] = {}
    erc7201_layouts: dict[str, list[tuple[str, str]]] = {}

    # 1. Per-contract state variables (depth 1 inside each concrete/abstract contract)
    for blk in _extract_contract_blocks(masked):
        if blk.kind in ("interface", "library"):
            continue
        slots: list[tuple[str, str]] = []
        for stmt in _extract_statements_at_block_top(
            masked, blk.open_brace_idx + 1, blk.close_brace_idx
        ):
            parsed = _parse_storage_stmt(stmt)
            if parsed is not None:
                slots.append(parsed)
        contract_layouts[blk.name] = slots

    # 2. ERC-7201 namespaced structs (at file level OR depth 2 inside contract/library!)
    for match in _STRUCT_HEADER_RE.finditer(masked):
        struct_start = match.start()
        open_brace = match.end() - 1
        close_brace = _find_matching_brace(masked, open_brace)
        # Look backward in ORIGINAL source (comments intact!) up to previous `{`, `}`, or `;`
        prev_sep = max(
            masked.rfind(";", 0, struct_start),
            masked.rfind("{", 0, struct_start),
            masked.rfind("}", 0, struct_start),
        )
        preamble = solidity_source[prev_sep + 1 : struct_start]
        ann = _ERC7201_ANNOTATION_RE.search(preamble)
        if not ann:
            continue
        ns_id = ann.group(1).strip()
        fields: list[tuple[str, str]] = []
        for stmt in _extract_statements_at_block_top(masked, open_brace + 1, close_brace):
            parsed = _parse_storage_stmt(stmt)
            if parsed is not None:
                fields.append(parsed)
        erc7201_layouts[ns_id] = fields

    return contract_layouts, erc7201_layouts


def _extract_storage_slots(solidity_source: str) -> list[tuple[str, str]]:
    """Backward-compatible helper returning flattened state slots across contracts."""
    contract_layouts, erc7201_layouts = _extract_scoped_storage_layouts(solidity_source)
    slots: list[tuple[str, str]] = []
    for contract_slots in contract_layouts.values():
        slots.extend(contract_slots)
    for ns_slots in erc7201_layouts.values():
        slots.extend(ns_slots)
    return slots


def _extract_functions_with_bodies(
    solidity_source: str,
) -> list[tuple[str, str, str, str]]:
    """Return list of `(fn_name, params, signature_tail, body_text)` using masked spans."""
    masked = _mask_strings_and_comments(solidity_source)
    results: list[tuple[str, str, str, str]] = []
    for match in _FUNCTION_SIG_RE.finditer(masked):
        fn_name = match.group("name")
        params = " ".join(solidity_source[match.start("params") : match.end("params")].split())
        tail = match.group("tail")
        start_idx = match.end()
        if start_idx >= len(masked) or masked[start_idx] != "{":
            continue
        end_idx = _find_matching_brace(masked, start_idx) + 1
        body = masked[start_idx:end_idx]
        results.append((fn_name, params, tail, body))
    return results


def _has_access_guard(signature_tail: str, body: str) -> bool:
    """Return True if signature or masked body enforces caller authorization."""
    for guard in _ACCESS_CONTROL_MODIFIERS:
        if re.search(rf"\b{guard}\b", signature_tail):
            return True
    if re.search(r"\b(?:_checkOwner|_checkRole|_checkAuthorized|_authorizeUpgrade)\s*\(", body):
        return True
    if re.search(rf"\bhasRole\s*\([^;]*{_SENDER_EXPR}", body):
        return True
    if re.search(rf"\brequire\s*\([^;]*{_SENDER_EXPR}", body):
        return True
    if re.search(
        rf"\bif\s*\([^;]*(?:{_SENDER_EXPR}\s*(?:!=|==)|(?:!=|==)\s*{_SENDER_EXPR})",
        body,
    ):
        return True
    if re.search(
        rf"\bpendingOwner\s*\(\s*\)\s*(?:==|!=)\s*{_SENDER_EXPR}"
        rf"|{_SENDER_EXPR}\s*(?:==|!=)\s*pendingOwner\s*\(\s*\)",
        body,
    ):
        return True
    return False


def _compare_slot_lists(
    scope_label: str,
    before_slots: list[tuple[str, str]],
    after_slots: list[tuple[str, str]],
) -> list[SolidityFinding]:
    """Compare ordered storage slots within one contract or ERC-7201 namespace without `break`."""
    if not before_slots:
        return []
    findings: list[SolidityFinding] = []
    for idx, (old_type, old_name) in enumerate(before_slots):
        if old_name == "__gap":
            continue
        if idx >= len(after_slots):
            findings.append(
                SolidityFinding(
                    finding_class=FindingClass.STORAGE_SLOT_COLLISION,
                    severity=Severity.CRITICAL,
                    title=f"[{scope_label}] Storage slot {idx} removed ({old_type} {old_name})",
                    description=(
                        f"Upgrade removes state variable `{old_type} {old_name}` at slot {idx} "
                        f"in `{scope_label}`, shifting or corrupting proxy storage layout."
                    ),
                    line_snippet=f"- {scope_label}.slot[{idx}]: {old_type} {old_name}",
                    confidence=0.95,
                    remediation_hint=(
                        "Append new storage variables only at the end or use EIP-7201 namespaced "
                        "storage structs; never remove or reorder existing slots."
                    ),
                )
            )
            continue
        new_type, new_name = after_slots[idx]
        if (new_type, new_name) != (old_type, old_name):
            findings.append(
                SolidityFinding(
                    finding_class=FindingClass.STORAGE_SLOT_COLLISION,
                    severity=Severity.CRITICAL,
                    title=(
                        f"[{scope_label}] Storage slot {idx} collision: "
                        f"`{old_type} {old_name}` -> `{new_type} {new_name}`"
                    ),
                    description=(
                        f"Proxy storage layout changed at slot {idx} in `{scope_label}`: "
                        f"previously `{old_type} {old_name}`, now `{new_type} {new_name}`. "
                        "Upgrading an existing proxy will corrupt live state."
                    ),
                    line_snippet=(
                        f"- {scope_label}.slot[{idx}]: {old_type} {old_name}\n"
                        f"+ {scope_label}.slot[{idx}]: {new_type} {new_name}"
                    ),
                    confidence=0.96,
                    remediation_hint=(
                        "Preserve exact ordering and types of all prior state variables; append "
                        "new fields only at the end (adjusting `__gap` accordingly)."
                    ),
                )
            )
    return findings


def _detect_storage_collision_from_sources(
    before_source: str, after_source: str
) -> list[SolidityFinding]:
    before_contracts, before_erc7201 = _extract_scoped_storage_layouts(before_source)
    after_contracts, after_erc7201 = _extract_scoped_storage_layouts(after_source)

    findings: list[SolidityFinding] = []

    # 1. Compare matching contract names directly (never merging ContractA and ContractB!)
    matched_before: set[str] = set()
    matched_after: set[str] = set()
    for name, b_slots in before_contracts.items():
        if name in after_contracts:
            matched_before.add(name)
            matched_after.add(name)
            findings.extend(_compare_slot_lists(name, b_slots, after_contracts[name]))

    # 2. Single-contract upgrade rename (e.g. VaultV1 -> VaultV2) when unambiguous
    unmatched_before = [k for k in before_contracts if k not in matched_before]
    unmatched_after = [k for k in after_contracts if k not in matched_after]
    if len(unmatched_before) == 1 and len(unmatched_after) == 1:
        b_name = unmatched_before[0]
        a_name = unmatched_after[0]
        findings.extend(
            _compare_slot_lists(
                f"{b_name}->{a_name}",
                before_contracts[b_name],
                after_contracts[a_name],
            )
        )

    # 3. Compare ERC-7201 namespaced storage structs independently by namespace ID
    for ns_id, b_fields in before_erc7201.items():
        if ns_id in after_erc7201:
            findings.extend(
                _compare_slot_lists(f"erc7201:{ns_id}", b_fields, after_erc7201[ns_id])
            )

    return findings


# ---------------------------------------------------------------------------
# Diff hunk reconstruction (comment/string-safe across multi-line hunks)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class _DiffHunk:
    header_context: str
    file_path: str
    lines: tuple[str, ...]


def _split_diff_hunks(diff_text: str) -> list[_DiffHunk]:
    """Split a unified diff into hunks while tracking file path and `@@` header context."""
    hunks: list[_DiffHunk] = []
    cur_file = ""
    cur_ctx = ""
    cur_lines: list[str] = []

    def _flush() -> None:
        if cur_lines:
            hunks.append(
                _DiffHunk(header_context=cur_ctx, file_path=cur_file, lines=tuple(cur_lines))
            )
            cur_lines.clear()

    for line in diff_text.splitlines():
        if line.startswith("diff --git "):
            _flush()
            parts = line.split()
            cur_file = parts[-1].removeprefix("b/") if len(parts) >= 4 else ""
            cur_ctx = ""
            continue
        if line.startswith("+++ "):
            raw_path = line[4:].strip()
            if raw_path != "/dev/null":
                cur_file = raw_path.removeprefix("b/")
            continue
        if line.startswith("--- "):
            continue
        if line.startswith("@@"):
            _flush()
            m = re.match(r"^@@[^@]*@@\s*(.*)$", line)
            cur_ctx = m.group(1).strip() if m else ""
            continue
        if line.startswith(("+", "-", " ")):
            cur_lines.append(line)
        elif line == "":
            cur_lines.append(" ")
    _flush()
    return hunks


def _reconstruct_masked_views(
    hunk: _DiffHunk,
) -> tuple[list[tuple[str, str, str]], list[tuple[str, str, str]]]:
    """Reconstruct `(before_rows, after_rows)` where each row is `(tag, masked_line, raw_line)`.

    Masking is applied on the FULL reconstructed before/after text so multi-line
    `/* ... */` block comments and multi-line strings are masked cleanly without leaking.
    """
    before_tags: list[str] = []
    before_raw: list[str] = []
    after_tags: list[str] = []
    after_raw: list[str] = []

    for line in hunk.lines:
        tag = line[0]
        payload = line[1:]
        if tag in ("-", " "):
            before_tags.append(tag)
            before_raw.append(payload)
        if tag in ("+", " "):
            after_tags.append(tag)
            after_raw.append(payload)

    before_masked_lines = _mask_strings_and_comments("\n".join(before_raw)).splitlines()
    after_masked_lines = _mask_strings_and_comments("\n".join(after_raw)).splitlines()

    # Pad if trailing empty line was dropped by splitlines()
    while len(before_masked_lines) < len(before_raw):
        before_masked_lines.append("")
    while len(after_masked_lines) < len(after_raw):
        after_masked_lines.append("")

    before_rows = list(zip(before_tags, before_masked_lines, before_raw, strict=True))
    after_rows = list(zip(after_tags, after_masked_lines, after_raw, strict=True))
    return before_rows, after_rows


def _extract_storage_vars_from_hunk_side(
    rows: list[tuple[str, str, str]],
    header_context: str,
) -> list[tuple[str, str, str]]:
    """Extract `(tag, norm_type, var_name)` storage declarations from one side of a diff hunk.

    Strictly ignores function/constructor/modifier/fallback/receive body local variables
    so `uint256 localOld = 1;` inside a function NEVER causes a false storage collision.
    """
    hunk_in_fn = bool(
        re.match(
            r"^(?:function|constructor|modifier|fallback|receive)\b",
            header_context,
        )
    )
    hunk_in_contract = bool(
        re.search(r"\b(?:abstract\s+)?contract\b", header_context)
    )
    has_contract_decl = hunk_in_contract or any(
        re.search(r"\b(?:abstract\s+)?contract\b", m) for _, m, _ in rows
    )
    has_erc7201 = any(_ERC7201_ANNOTATION_RE.search(r) for _, _, r in rows)
    has_imperative = any(_IMPERATIVE_STMT_RE.match(m) for _, m, _ in rows)

    results: list[tuple[str, str, str]] = []
    # Track brace nesting relative to storage scope:
    # scope_depth == 0 means at contract/struct storage level; > 0 means inside a nested block.
    scope_depth = 1 if hunk_in_fn else 0
    in_storage_struct = False
    pending_stmt = ""
    pending_tags: set[str] = set()
    pending_raw_for_7201 = ""

    for tag, masked_line, raw_line in rows:
        stripped = masked_line.strip()
        pending_raw_for_7201 += "\n" + raw_line

        # Detect entering a contract header at top level
        if re.search(r"\b(?:abstract\s+)?contract\b", stripped) and "{" in stripped:
            scope_depth = 0
            pending_stmt = ""
            pending_tags.clear()
            continue

        # Detect entering an ERC-7201 namespaced struct
        if _STRUCT_HEADER_RE.search(stripped):
            if _ERC7201_ANNOTATION_RE.search(pending_raw_for_7201):
                in_storage_struct = True
                pending_stmt = ""
                pending_tags.clear()
                pending_raw_for_7201 = ""
                continue
            scope_depth += stripped.count("{") - stripped.count("}")
            pending_stmt = ""
            pending_tags.clear()
            continue

        # Detect entering a function/constructor/modifier/fallback/receive or nested block
        if scope_depth == 0 and not in_storage_struct:
            if re.match(
                r"^(?:function|constructor|modifier|fallback|receive)\b",
                stripped,
            ):
                pending_stmt = ""
                pending_tags.clear()
                scope_depth += stripped.count("{") - stripped.count("}")
                continue

        if scope_depth > 0:
            scope_depth += stripped.count("{") - stripped.count("}")
            if scope_depth < 0:
                scope_depth = 0
            continue

        if in_storage_struct and "}" in stripped:
            in_storage_struct = False
            pending_stmt = ""
            pending_tags.clear()
            continue

        if "{" in stripped:
            scope_depth += stripped.count("{") - stripped.count("}")
            pending_stmt = ""
            pending_tags.clear()
            continue
        if "}" in stripped:
            pending_stmt = ""
            pending_tags.clear()
            continue

        if not stripped:
            continue

        pending_stmt = (pending_stmt + " " + stripped).strip()
        pending_tags.add(tag)

        if ";" in pending_stmt:
            for part in pending_stmt.split(";"):
                candidate = part.strip()
                if not candidate:
                    continue
                stmt = candidate + ";"
                parsed = _parse_storage_stmt(stmt)
                if parsed is not None:
                    # Without explicit contract/ERC-7201 context, require state-var cues
                    # when imperative statements exist (avoids mid-function false positives).
                    is_explicit_state = bool(
                        _STATE_VISIBILITY_RE.search(stmt)
                        or stmt.lstrip().startswith("mapping")
                    )
                    if (
                        not has_contract_decl
                        and not has_erc7201
                        and not in_storage_struct
                        and has_imperative
                        and not is_explicit_state
                    ):
                        continue
                    eff_tag = (
                        "+"
                        if "+" in pending_tags
                        else ("-" if "-" in pending_tags else " ")
                    )
                    results.append((eff_tag, parsed[0], parsed[1]))
            pending_stmt = ""
            pending_tags.clear()
            pending_raw_for_7201 = ""

    return results


def _detect_storage_collision_from_diff(diff_text: str) -> list[SolidityFinding]:
    """Scope-aware slot-collision check when only a unified diff is given."""
    findings: list[SolidityFinding] = []
    for hunk in _split_diff_hunks(diff_text):
        before_rows, after_rows = _reconstruct_masked_views(hunk)
        before_vars = _extract_storage_vars_from_hunk_side(before_rows, hunk.header_context)
        after_vars = _extract_storage_vars_from_hunk_side(after_rows, hunk.header_context)

        removed_vars = [(t, n) for tag, t, n in before_vars if tag == "-"]
        added_vars = [(t, n) for tag, t, n in after_vars if tag == "+"]

        # Check altered/reordered storage declarations
        if removed_vars and added_vars and removed_vars != added_vars:
            pair_count = max(len(removed_vars), len(added_vars))
            for idx in range(pair_count):
                old_pair = removed_vars[idx] if idx < len(removed_vars) else None
                new_pair = added_vars[idx] if idx < len(added_vars) else None
                if old_pair == new_pair:
                    continue
                if old_pair is not None and old_pair[1] == "__gap":
                    continue
                snippet_parts: list[str] = []
                if old_pair is not None:
                    snippet_parts.append(f"- {old_pair[0]} {old_pair[1]}")
                if new_pair is not None:
                    snippet_parts.append(f"+ {new_pair[0]} {new_pair[1]}")
                title_suffix = (
                    f": `{old_pair[1]}` -> `{new_pair[1]}`"
                    if old_pair and new_pair
                    else (
                        f": `{old_pair[1]}`"
                        if old_pair
                        else f": `{new_pair[1]}`"  # type: ignore[index]
                    )
                )
                findings.append(
                    SolidityFinding(
                        finding_class=FindingClass.STORAGE_SLOT_COLLISION,
                        severity=Severity.CRITICAL,
                        title=(
                            "Storage variable declaration altered or reordered "
                            f"in diff{title_suffix}"
                        ),
                        description=(
                            f"Removed state vars {removed_vars} do not match added state vars "
                            f"{added_vars}, indicating potential proxy storage-slot collision."
                        ),
                        line_snippet=" / ".join(snippet_parts),
                        confidence=0.90,
                        remediation_hint=(
                            "Verify full `forge inspect <Contract> storage-layout` diff "
                            "before upgrade."
                        ),
                    )
                )
            continue

        # Check added state variables inserted above an existing context state variable
        seen_added: list[tuple[str, str]] = []
        for tag, vtype, vname in after_vars:
            if tag == "+":
                seen_added.append((vtype, vname))
            elif tag == " " and seen_added and vname != "__gap":
                for add_type, add_name in seen_added:
                    findings.append(
                        SolidityFinding(
                            finding_class=FindingClass.STORAGE_SLOT_COLLISION,
                            severity=Severity.CRITICAL,
                            title=(
                                f"State variable `{add_name}` inserted above "
                                f"existing slot `{vname}`"
                            ),
                            description=(
                                f"Added state variable `{add_type} {add_name}` precedes existing "
                                f"state variable `{vtype} {vname}` in the diff hunk, shifting "
                                "subsequent proxy storage slots."
                            ),
                            line_snippet=f"+ {add_type} {add_name}; (before {vtype} {vname})",
                            confidence=0.92,
                            remediation_hint=(
                                "Move newly added state variables below all existing slots."
                            ),
                        )
                    )
                seen_added.clear()

    return findings


def _extract_fn_guards_map(masked_text: str) -> dict[str, tuple[set[str], str]]:
    """Extract `fn_name -> (guard_modifiers_set, normalized_header)` across multi-line headers."""
    out: dict[str, tuple[set[str], str]] = {}
    for match in _FUNCTION_SIG_RE.finditer(masked_text):
        fn_name = match.group("name")
        tail = match.group("tail")
        guards = {
            g for g in _ACCESS_OR_REENTRANCY_GUARDS if re.search(rf"\b{g}\b", tail)
        }
        norm_hdr = " ".join(match.group(0).split())
        if fn_name in out:
            prev_guards, prev_hdr = out[fn_name]
            out[fn_name] = (prev_guards | guards, prev_hdr)
        else:
            out[fn_name] = (guards, norm_hdr)
    return out


def _detect_removed_guards_from_diff(
    diff_text: str,
) -> tuple[list[SolidityFinding], list[str]]:
    """Detect removed access/reentrancy modifiers (single- or multi-line) and caller checks."""
    findings: list[SolidityFinding] = []
    flagged_sigs: list[str] = []

    for hunk in _split_diff_hunks(diff_text):
        before_rows, after_rows = _reconstruct_masked_views(hunk)
        before_masked = "\n".join(m for _, m, _ in before_rows)
        after_masked = "\n".join(m for _, m, _ in after_rows)

        before_fns = _extract_fn_guards_map(before_masked)
        after_fns = _extract_fn_guards_map(after_masked)

        reported_guards_in_hunk: set[str] = set()
        for fn, (old_guards, old_hdr) in before_fns.items():
            if not old_guards or fn not in after_fns:
                continue
            new_guards, new_hdr = after_fns[fn]
            dropped = sorted(old_guards - new_guards)
            if dropped:
                reported_guards_in_hunk.update(dropped)
                flagged_sigs.append(new_hdr)
                findings.append(
                    SolidityFinding(
                        finding_class=FindingClass.REMOVED_ACCESS_OR_REENTRANCY_GUARD,
                        severity=Severity.CRITICAL,
                        title=f"Removed guard modifier(s) {', '.join(dropped)} on `{fn}`",
                        description=(
                            f"Function `{fn}` dropped protection modifier(s) {dropped} "
                            "between the previous and updated revision."
                        ),
                        line_snippet=f"- {old_hdr}\n+ {new_hdr}"[:1024],
                        confidence=0.95,
                        remediation_hint=(
                            "Restore the access-control or reentrancy guard modifier, or verify "
                            "an equivalent internal check enforces the same invariant."
                        ),
                    )
                )

        # Fallback: standalone removed modifier line when `function <name>` sat above the hunk
        removed_mod_lines: list[tuple[str, str]] = []
        added_mod_names: set[str] = set()
        for tag, m_line, _raw_line in after_rows:
            if tag == "+":
                for g in _ACCESS_OR_REENTRANCY_GUARDS:
                    if re.search(rf"\b{g}\b", m_line):
                        added_mod_names.add(g)
        for tag, m_line, raw_line in before_rows:
            if tag != "-":
                continue
            stripped = m_line.strip()
            if not stripped or _FUNCTION_SIG_RE.search(stripped):
                continue
            for g in _ACCESS_OR_REENTRANCY_GUARDS:
                if g in reported_guards_in_hunk or g in added_mod_names:
                    continue
                if re.fullmatch(rf"{g}(?:\s*\([^)]*\))?", stripped):
                    removed_mod_lines.append((g, raw_line.strip()))

        if removed_mod_lines:
            ctx_fn_match = re.search(r"\bfunction\s+([A-Za-z_][A-Za-z0-9_]*)", hunk.header_context)
            fn_label = ctx_fn_match.group(1) if ctx_fn_match else "hunk_target"
            dropped_names = sorted({g for g, _ in removed_mod_lines})
            findings.append(
                SolidityFinding(
                    finding_class=FindingClass.REMOVED_ACCESS_OR_REENTRANCY_GUARD,
                    severity=Severity.CRITICAL,
                    title=f"Removed guard modifier(s) {', '.join(dropped_names)} on `{fn_label}`",
                    description=(
                        f"Standalone modifier line(s) {dropped_names} removed in `{fn_label}` "
                        "without a replacement guard in the diff hunk."
                    ),
                    line_snippet="\n".join(f"- {ln}" for _, ln in removed_mod_lines)[:1024],
                    confidence=0.92,
                    remediation_hint=(
                        "Restore the access-control or reentrancy guard modifier, or verify "
                        "an equivalent internal check enforces the same invariant."
                    ),
                )
            )

        # Explicit caller / reentrancy checks removed from function bodies (report ALL)
        removed_sender_guards = [
            raw.strip()
            for tag, m_line, raw in before_rows
            if tag == "-" and _REMOVED_SENDER_GUARD_RE.search(m_line)
        ]
        added_sender_guards = [
            raw.strip()
            for tag, m_line, raw in after_rows
            if tag == "+" and _REMOVED_SENDER_GUARD_RE.search(m_line)
        ]
        if removed_sender_guards and not added_sender_guards:
            for removed_line in removed_sender_guards:
                findings.append(
                    SolidityFinding(
                        finding_class=FindingClass.REMOVED_ACCESS_OR_REENTRANCY_GUARD,
                        severity=Severity.CRITICAL,
                        title=(
                            f"Removed explicit caller/reentrancy guard: `{removed_line[:60]}`"
                        ),
                        description=(
                            "An explicit `msg.sender` / `_msgSender()` / `_checkOwner()` / "
                            "`_checkRole()` / `_nonReentrantBefore()` check was removed without "
                            "an added replacement in the diff."
                        ),
                        line_snippet=f"- {removed_line}"[:1024],
                        confidence=0.88,
                        remediation_hint=(
                            "Verify caller authorization and reentrancy invariants remain enforced."
                        ),
                    )
                )

    return findings, flagged_sigs


def _detect_initializer_issues(source_text: str) -> tuple[list[SolidityFinding], list[str]]:
    """Detect missing `initializer` modifier or missing `_disableInitializers()` in constructors.

    Excludes `interface`, `library`, and `abstract contract` from `_disableInitializers()`
    checks to eliminate false positives on non-deployable contracts.
    """
    masked = _mask_strings_and_comments(source_text)
    findings: list[SolidityFinding] = []
    flagged_sigs: list[str] = []

    is_upgradeable = bool(
        re.search(
            r"\b(?:Initializable|UUPSUpgradeable|Upgradeable|function\s+initialize\s*\()",
            masked,
        )
    )
    if not is_upgradeable:
        return findings, flagged_sigs

    # 1. Public/external initialize entrypoint missing initializer/reinitializer modifier
    for fn_name, params, tail, _body in _extract_functions_with_bodies(source_text):
        if fn_name in ("initialize", "init", "__init"):
            is_exposed = bool(re.search(r"\b(?:public|external)\b", tail))
            has_init_mod = bool(re.search(r"\b(?:initializer|reinitializer\s*\()", tail))
            if is_exposed and not has_init_mod:
                sig = f"function {fn_name}({params}) {' '.join(tail.split())}".strip()
                flagged_sigs.append(sig)
                findings.append(
                    SolidityFinding(
                        finding_class=FindingClass.MISSING_INITIALIZER,
                        severity=Severity.CRITICAL,
                        title=f"Unprotected upgradeable `{fn_name}` missing `initializer` modifier",
                        description=(
                            f"Public/external `{fn_name}` lacks `initializer`/`reinitializer` "
                            "modifier, allowing repeated initialization or ownership takeover."
                        ),
                        line_snippet=sig[:1024],
                        confidence=0.95,
                        remediation_hint=(
                            "Add OpenZeppelin `initializer` (or `reinitializer(version)`) modifier "
                            "to the initialization entrypoint."
                        ),
                    )
                )

    # 2. Missing `_disableInitializers()` — check ONLY concrete `contract` blocks!
    blocks = _extract_contract_blocks(masked)
    if blocks:
        for blk in blocks:
            if blk.kind != "contract":
                # Exclude `interface`, `abstract contract`, and `library`!
                continue
            blk_masked = masked[blk.open_brace_idx : blk.close_brace_idx + 1]
            has_concrete_init = any(
                fn_name == "initialize"
                for fn_name, _, _, _ in _extract_functions_with_bodies(blk_masked)
            )
            if has_concrete_init and not re.search(r"\b_disableInitializers\s*\(\s*\)", blk_masked):
                findings.append(
                    SolidityFinding(
                        finding_class=FindingClass.MISSING_INITIALIZER,
                        severity=Severity.HIGH,
                        title=(
                            f"Implementation contract `{blk.name}` missing "
                            "`_disableInitializers()` in constructor"
                        ),
                        description=(
                            f"Concrete upgradeable implementation `{blk.name}` defines "
                            "`initialize(...)` without locking the implementation contract via "
                            "`constructor() { _disableInitializers(); }`."
                        ),
                        line_snippet=(
                            f"contract {blk.name} {{ /* missing _disableInitializers(); */ }}"
                        ),
                        confidence=0.90,
                        remediation_hint=(
                            "Add `/// @custom:oz-upgrades-unsafe-allow constructor` and "
                            "`constructor() { _disableInitializers(); }` to lock the logic."
                        ),
                    )
                )
    else:
        # Partial diff snippet with no enclosing contract/interface/abstract header
        has_non_concrete_kw = bool(
            re.search(r"\b(?:interface|abstract\s+contract|library)\b", masked)
        )
        has_concrete_init = any(
            fn_name == "initialize"
            for fn_name, _, _, _ in _extract_functions_with_bodies(source_text)
        )
        if (
            not has_non_concrete_kw
            and has_concrete_init
            and not re.search(r"\b_disableInitializers\s*\(\s*\)", masked)
        ):
            findings.append(
                SolidityFinding(
                    finding_class=FindingClass.MISSING_INITIALIZER,
                    severity=Severity.HIGH,
                    title="Implementation contract missing `_disableInitializers()` in constructor",
                    description=(
                        "Upgradeable implementation defines `initialize(...)` without locking "
                        "the logic contract via `constructor() { _disableInitializers(); }`."
                    ),
                    line_snippet="constructor() { /* missing _disableInitializers(); */ }",
                    confidence=0.90,
                    remediation_hint=(
                        "Add `/// @custom:oz-upgrades-unsafe-allow constructor` and "
                        "`constructor() { _disableInitializers(); }` to lock the logic contract."
                    ),
                )
            )
    return findings, flagged_sigs


def _body_has_yul_delegatecall(masked_body: str) -> bool:
    """Return True if a masked function body contains Yul `assembly { ... delegatecall(...) }`."""
    for match in _ASSEMBLY_BLOCK_RE.finditer(masked_body):
        open_brace = match.end() - 1
        close_brace = _find_matching_brace(masked_body, open_brace)
        asm_block = masked_body[open_brace : close_brace + 1]
        if re.search(r"\bdelegatecall\s*\(", asm_block):
            return True
    return False


def _detect_dangerous_opcodes(source_text: str) -> tuple[list[SolidityFinding], list[str]]:
    """Detect unprotected `delegatecall` (Solidity + Yul assembly) or `selfdestruct`."""
    findings: list[SolidityFinding] = []
    flagged_sigs: list[str] = []
    for fn_name, params, tail, body in _extract_functions_with_bodies(source_text):
        is_exposed = bool(re.search(r"\b(?:public|external)\b", tail))
        if not is_exposed or _has_access_guard(tail, body):
            continue
        sig = f"function {fn_name}({params}) {' '.join(tail.split())}".strip()
        has_sol_delegatecall = bool(re.search(r"\.\s*delegatecall\s*\(", body))
        has_yul_delegatecall = _body_has_yul_delegatecall(body)
        if has_sol_delegatecall or has_yul_delegatecall:
            kind_note = (
                "Yul inline assembly `delegatecall`"
                if has_yul_delegatecall and not has_sol_delegatecall
                else "`delegatecall`"
            )
            flagged_sigs.append(sig)
            findings.append(
                SolidityFinding(
                    finding_class=FindingClass.UNPROTECTED_DELEGATECALL,
                    severity=Severity.CRITICAL,
                    title=f"Unprotected {kind_note} in `{fn_name}`",
                    description=(
                        f"Exposed function `{fn_name}` executes {kind_note} without an "
                        "access-control modifier or `msg.sender`/`_msgSender()` guard."
                    ),
                    line_snippet=f"{sig} {{ ...delegatecall(...) }}"[:1024],
                    confidence=0.94,
                    remediation_hint=(
                        "Restrict `delegatecall` to immutable trusted libraries or strict "
                        "governance/owner access controls."
                    ),
                )
            )
        if re.search(r"\b(?:selfdestruct|suicide)\s*\(", body):
            flagged_sigs.append(sig)
            findings.append(
                SolidityFinding(
                    finding_class=FindingClass.UNPROTECTED_SELFDESTRUCT,
                    severity=Severity.CRITICAL,
                    title=f"Unprotected `selfdestruct` in `{fn_name}`",
                    description=(
                        f"Exposed function `{fn_name}` invokes `selfdestruct` without an "
                        "access-control modifier or `msg.sender` guard."
                    ),
                    line_snippet=f"{sig} {{ ...selfdestruct(...) }}"[:1024],
                    confidence=0.96,
                    remediation_hint=(
                        "Remove `selfdestruct` (deprecated under EIP-6780) or strictly restrict."
                    ),
                )
            )
    return findings, flagged_sigs


def _detect_erc4626_and_precision_from_diff(diff_text: str) -> list[SolidityFinding]:
    """Detect ERC-4626 rounding regressions and ALL division-before-multiplication lines."""
    findings: list[SolidityFinding] = []
    removed_block: list[str] = []
    added_lines: list[tuple[str, str]] = []  # (masked_stripped, raw_stripped)
    in_erc4626_context = False

    for hunk in _split_diff_hunks(diff_text):
        if _ERC4626_FN_RE.search(hunk.header_context):
            in_erc4626_context = True
        before_rows, after_rows = _reconstruct_masked_views(hunk)
        for tag, m_line, _raw in before_rows:
            cleaned = m_line.strip()
            if _ERC4626_FN_RE.search(cleaned):
                in_erc4626_context = True
            if tag == "-":
                removed_block.append(cleaned)
        for tag, m_line, raw in after_rows:
            cleaned = m_line.strip()
            if _ERC4626_FN_RE.search(cleaned):
                in_erc4626_context = True
            if tag == "+":
                added_lines.append((cleaned, raw.strip()))

    removed_joined = "\n".join(removed_block)
    added_joined = "\n".join(m for m, _ in added_lines)

    # 1. ERC-4626 rounding flip (Ceil/Up -> Floor/Down) or virtual offset removal
    rounding_flipped = (
        re.search(r"\b(?:Rounding\.Ceil|Rounding\.Up|mulDivUp)\b", removed_joined)
        and re.search(r"\b(?:Rounding\.Floor|Rounding\.Down|mulDivDown)\b", added_joined)
    )
    offset_pat = r"\b_decimalsOffset\s*\(\)|totalSupply\s*\(\)\s*\+\s*10\s*\*\*"
    offset_removed = re.search(offset_pat, removed_joined) and not re.search(
        offset_pat, added_joined
    )
    naive_vault_ratio = (
        in_erc4626_context
        and re.search(r"totalSupply\s*\(\)\s*==\s*0", added_joined)
        and not re.search(r"_decimalsOffset|VIRTUAL_SHARES|DEAD_SHARES", added_joined)
    )
    if rounding_flipped or offset_removed or naive_vault_ratio:
        reason = (
            "Vault rounding switched from Ceil/Up to Floor/Down"
            if rounding_flipped
            else (
                "ERC-4626 virtual shares/offset defense was removed"
                if offset_removed
                else "ERC-4626 1:1 first-depositor mint added without virtual/dead-shares offset"
            )
        )
        first_added = next((r for m, r in added_lines if m), "ERC-4626 rounding change")
        findings.append(
            SolidityFinding(
                finding_class=FindingClass.ERC4626_ROUNDING_OR_INFLATION,
                severity=Severity.HIGH,
                title="ERC-4626 vault rounding or inflation-attack regression",
                description=(
                    f"{reason}. Vault share/asset math must always round in favor of the vault."
                ),
                line_snippet=first_added[:200],
                confidence=0.88,
                remediation_hint=(
                    "Round in favor of the vault (deposit/redeem down, mint/withdraw up) and "
                    "retain OpenZeppelin virtual offset (`_decimalsOffset()`)."
                ),
            )
        )

    # 2. Division before multiplication across ALL added lines (no premature `break`!)
    for masked_line, raw_line in added_lines:
        if not masked_line:
            continue
        if _DIV_BEFORE_MUL_RE.search(masked_line):
            findings.append(
                SolidityFinding(
                    finding_class=FindingClass.DIVISION_BEFORE_MULTIPLICATION,
                    severity=Severity.HIGH,
                    title=f"Precision loss via division before multiplication: `{raw_line[:64]}`",
                    description=(
                        "Added arithmetic divides before multiplying in fixed-point Solidity math, "
                        "truncating intermediate precision toward zero."
                    ),
                    line_snippet=raw_line[:200],
                    confidence=0.85,
                    remediation_hint=(
                        "Reorder operations to multiply before dividing or use full-precision "
                        "`Math.mulDiv(a, b, denominator)`."
                    ),
                )
            )

    return findings


def _dedupe_findings(findings: list[SolidityFinding]) -> tuple[SolidityFinding, ...]:
    seen: set[tuple[FindingClass, str, str]] = set()
    unique: list[SolidityFinding] = []
    for f in findings:
        key = (f.finding_class, f.title, f.line_snippet)
        if key not in seen:
            seen.add(key)
            unique.append(f)
    severity_rank = {
        Severity.CRITICAL: 0,
        Severity.HIGH: 1,
        Severity.MEDIUM: 2,
        Severity.LOW: 3,
        Severity.INFO: 4,
    }
    unique.sort(key=lambda f: (severity_rank[f.severity], -f.confidence, f.title))
    return tuple(unique)


def _format_interface_stub(raw_sig: str) -> str | None:
    """Convert a flagged Solidity function header into a valid `interface ITarget` stub."""
    cleaned = " ".join(raw_sig.split())
    m = _FUNCTION_SIG_RE.search(cleaned)
    if not m:
        return None
    fn_name = m.group("name")
    params = m.group("params").strip()
    if "..." in params:
        return f"    // function {fn_name}(...) external; // TODO: fill exact ABI parameters"

    # Normalize parameter data locations for interface (reference types need calldata/memory)
    norm_params_list: list[str] = []
    if params:
        for param in params.split(","):
            p = " ".join(param.split())
            if not p:
                continue
            tokens = p.split()
            if (
                tokens
                and (tokens[0] in ("bytes", "string") or tokens[0].endswith("]"))
                and not any(loc in tokens for loc in ("calldata", "memory"))
            ):
                tokens.insert(1, "calldata")
            norm_params_list.append(" ".join(tokens))
    norm_params = ", ".join(norm_params_list)

    tail = m.group("tail")
    mutability = ""
    for kw in ("pure", "view", "payable"):
        if re.search(rf"\b{kw}\b", tail):
            mutability = f" {kw}"
            break
    ret_match = re.search(r"\breturns\s*\([^)]*\)", tail)
    ret_clause = f" {' '.join(ret_match.group(0).split())}" if ret_match else ""
    return f"    function {fn_name}({norm_params}) external{mutability}{ret_clause};"


def _build_interface_stubs(report: DiffAnalysisReport) -> list[str]:
    """Build deduplicated, compilable `interface ITarget` stubs from report signatures/findings."""
    candidates: list[str] = list(report.flagged_signatures)
    for f in report.findings:
        for line in f.line_snippet.splitlines():
            stripped = line.lstrip("+- ").strip()
            if "function " in stripped:
                candidates.append(stripped)

    stubs: list[str] = []
    seen: set[str] = set()
    for raw in candidates:
        stub = _format_interface_stub(raw)
        if stub and stub not in seen:
            seen.add(stub)
            stubs.append(stub)
    if not stubs:
        stubs.append("    // Add target ABI entrypoints here for manual fork verification.")
    return stubs


# ---------------------------------------------------------------------------
# SQLite Cross-Run Alert & Cursor Persistence
# ---------------------------------------------------------------------------


def compute_finding_hash(target_name: str, finding: SolidityFinding) -> str:
    """Compute a stable SHA-256 deduplication key for a finding on a target."""
    payload = "|".join(
        [
            target_name.strip(),
            finding.finding_class.value,
            finding.title.strip(),
            finding.line_snippet.strip(),
        ]
    )
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


class AlertStateStore:
    """SQLite (WAL + busy_timeout=5000) cross-run cursor & alert deduplication store."""

    def __init__(self, db_path: Path | str = ":memory:") -> None:
        self._lock = threading.RLock()
        self._closed = False
        self._db_path = str(db_path)
        if self._db_path != ":memory:":
            Path(self._db_path).parent.mkdir(parents=True, exist_ok=True)
        self._conn = sqlite3.connect(
            self._db_path,
            check_same_thread=False,
            isolation_level=None,
            timeout=5.0,
        )
        self._init_schema()

    def _init_schema(self) -> None:
        with self._lock:
            self._conn.execute("PRAGMA busy_timeout = 5000")
            if self._db_path != ":memory:":
                self._conn.execute("PRAGMA journal_mode = WAL")
            self._conn.execute(
                """
                CREATE TABLE IF NOT EXISTS github_repo_cursors (
                    repo TEXT PRIMARY KEY,
                    last_sha TEXT NOT NULL,
                    etag TEXT NOT NULL,
                    updated_at TEXT NOT NULL
                )
                """
            )
            self._conn.execute(
                """
                CREATE TABLE IF NOT EXISTS evm_chain_cursors (
                    chain_id INTEGER PRIMARY KEY,
                    last_block INTEGER NOT NULL,
                    updated_at TEXT NOT NULL
                )
                """
            )
            self._conn.execute(
                """
                CREATE TABLE IF NOT EXISTS seen_finding_hashes (
                    finding_hash TEXT PRIMARY KEY,
                    target_name TEXT NOT NULL,
                    finding_class TEXT NOT NULL,
                    title TEXT NOT NULL,
                    first_seen_at TEXT NOT NULL
                )
                """
            )

    def __enter__(self) -> AlertStateStore:
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()

    def close(self) -> None:
        with self._lock:
            if not self._closed:
                self._closed = True
                self._conn.close()

    def _ensure_open(self) -> None:
        if self._closed:
            raise RuntimeError("AlertStateStore is closed")

    def get_repo_cursor(self, repo: str) -> tuple[str | None, str | None]:
        key = validate_non_empty_str(repo, "repo", max_len=200)
        with self._lock:
            self._ensure_open()
            row = self._conn.execute(
                "SELECT last_sha, etag FROM github_repo_cursors WHERE repo = ?",
                (key,),
            ).fetchone()
            if row is None:
                return None, None
            return (str(row[0]) or None, str(row[1]) or None)

    def set_repo_cursor(self, repo: str, last_sha: str, etag: str = "") -> None:
        key = validate_non_empty_str(repo, "repo", max_len=200)
        sha = validate_non_empty_str(last_sha, "last_sha", max_len=64)
        et = etag.strip()
        now = datetime.now(tz=UTC).isoformat()
        with self._lock:
            self._ensure_open()
            self._conn.execute(
                """
                INSERT INTO github_repo_cursors (repo, last_sha, etag, updated_at)
                VALUES (?, ?, ?, ?)
                ON CONFLICT(repo) DO UPDATE SET
                    last_sha = excluded.last_sha,
                    etag = excluded.etag,
                    updated_at = excluded.updated_at
                """,
                (key, sha, et, now),
            )

    def get_chain_cursor(self, chain_id: int) -> int | None:
        cid = validate_positive_int(chain_id, "chain_id")
        with self._lock:
            self._ensure_open()
            row = self._conn.execute(
                "SELECT last_block FROM evm_chain_cursors WHERE chain_id = ?",
                (cid,),
            ).fetchone()
            return int(row[0]) if row is not None else None

    def set_chain_cursor(self, chain_id: int, last_block: int) -> None:
        cid = validate_positive_int(chain_id, "chain_id")
        blk = validate_positive_int(last_block, "last_block")
        now = datetime.now(tz=UTC).isoformat()
        with self._lock:
            self._ensure_open()
            self._conn.execute(
                """
                INSERT INTO evm_chain_cursors (chain_id, last_block, updated_at)
                VALUES (?, ?, ?)
                ON CONFLICT(chain_id) DO UPDATE SET
                    last_block = excluded.last_block,
                    updated_at = excluded.updated_at
                """,
                (cid, blk, now),
            )

    def is_finding_seen(self, finding_hash: str) -> bool:
        fh = validate_non_empty_str(finding_hash, "finding_hash", max_len=128)
        with self._lock:
            self._ensure_open()
            row = self._conn.execute(
                "SELECT 1 FROM seen_finding_hashes WHERE finding_hash = ? LIMIT 1",
                (fh,),
            ).fetchone()
            return row is not None

    def mark_finding_seen(
        self,
        finding_hash: str,
        *,
        target_name: str,
        finding_class: str,
        title: str,
    ) -> bool:
        """Atomically record a finding hash. Returns True if newly inserted, False if duplicate."""
        fh = validate_non_empty_str(finding_hash, "finding_hash", max_len=128)
        tname = validate_non_empty_str(target_name, "target_name", max_len=128)
        fcls = validate_non_empty_str(finding_class, "finding_class", max_len=64)
        ftitle = validate_non_empty_str(title, "title", max_len=256)
        now = datetime.now(tz=UTC).isoformat()
        with self._lock:
            self._ensure_open()
            cur = self._conn.execute(
                """
                INSERT OR IGNORE INTO seen_finding_hashes
                    (finding_hash, target_name, finding_class, title, first_seen_at)
                VALUES (?, ?, ?, ?, ?)
                """,
                (fh, tname, fcls, ftitle, now),
            )
            return cur.rowcount == 1

    def filter_new_findings(
        self,
        target_name: str,
        findings: tuple[SolidityFinding, ...] | list[SolidityFinding],
    ) -> tuple[SolidityFinding, ...]:
        """Atomically mark and return only previously unseen findings."""
        new_items: list[SolidityFinding] = []
        for f in findings:
            fhash = compute_finding_hash(target_name, f)
            if self.mark_finding_seen(
                fhash,
                target_name=target_name,
                finding_class=f.finding_class.value,
                title=f.title,
            ):
                new_items.append(f)
        return tuple(new_items)


# ---------------------------------------------------------------------------
# Web3DiffWatcher
# ---------------------------------------------------------------------------


class Web3DiffWatcher:
    """Deterministic Solidity diff & proxy-upgrade watcher with strict human-only gating."""

    auto_submit_enabled: bool = AUTO_SUBMIT_ENABLED

    def attempt_auto_submit(self, *args: Any, **kwargs: Any) -> None:
        """Permanently disabled guard enforcing the anti-ban human-only invariant."""
        raise AutoSubmitBlockedError(
            "Auto-submission to security disclosure/SEAL is permanently disabled. "
            "Review the deterministic findings and local Foundry test scaffold manually."
        )

    def analyze_upgrade_sources(
        self,
        *,
        target_name: str,
        before_source: str,
        after_source: str,
        contract_address: str | None = None,
        block_number: int | None = None,
    ) -> DiffAnalysisReport:
        """Compare pre- and post-upgrade Solidity sources deterministically."""
        target = validate_non_empty_str(target_name, "target_name", max_len=128)
        before_txt = validate_non_empty_str(
            before_source, "before_source", max_len=2_000_000, allow_newlines=True
        )
        after_txt = validate_non_empty_str(
            after_source, "after_source", max_len=2_000_000, allow_newlines=True
        )

        unified_diff = "\n".join(
            difflib.unified_diff(
                before_txt.splitlines(),
                after_txt.splitlines(),
                fromfile=f"{target}_before.sol",
                tofile=f"{target}_after.sol",
                lineterm="",
            )
        )

        findings: list[SolidityFinding] = []
        flagged_sigs: list[str] = []

        findings.extend(_detect_storage_collision_from_sources(before_txt, after_txt))
        guard_findings, guard_sigs = _detect_removed_guards_from_diff(unified_diff)
        findings.extend(guard_findings)
        flagged_sigs.extend(guard_sigs)

        init_findings, init_sigs = _detect_initializer_issues(after_txt)
        findings.extend(init_findings)
        flagged_sigs.extend(init_sigs)

        opcode_findings, opcode_sigs = _detect_dangerous_opcodes(after_txt)
        findings.extend(opcode_findings)
        flagged_sigs.extend(opcode_sigs)

        findings.extend(_detect_erc4626_and_precision_from_diff(unified_diff))

        return self._build_report(
            target_name=target,
            findings=findings,
            flagged_signatures=flagged_sigs,
            contract_address=contract_address,
            block_number=block_number,
        )

    def analyze_diff(
        self,
        *,
        target_name: str,
        diff_text: str,
        contract_address: str | None = None,
        block_number: int | None = None,
    ) -> DiffAnalysisReport:
        """Analyze a unified Solidity diff without requiring full before/after files."""
        target = validate_non_empty_str(target_name, "target_name", max_len=128)
        diff = validate_non_empty_str(
            diff_text, "diff_text", max_len=2_000_000, allow_newlines=True
        )

        # Reconstruct added+context view for single-file checks (initializer / opcodes)
        reconstructed_after_lines: list[str] = []
        for line in diff.splitlines():
            if line.startswith(("---", "+++", "@@", "diff --git", "index ")):
                continue
            if line.startswith("+") or line.startswith(" "):
                reconstructed_after_lines.append(line[1:])
        reconstructed_after = "\n".join(reconstructed_after_lines)

        findings: list[SolidityFinding] = []
        flagged_sigs: list[str] = []

        findings.extend(_detect_storage_collision_from_diff(diff))
        guard_findings, guard_sigs = _detect_removed_guards_from_diff(diff)
        findings.extend(guard_findings)
        flagged_sigs.extend(guard_sigs)

        init_findings, init_sigs = _detect_initializer_issues(reconstructed_after)
        findings.extend(init_findings)
        flagged_sigs.extend(init_sigs)

        opcode_findings, opcode_sigs = _detect_dangerous_opcodes(reconstructed_after)
        findings.extend(opcode_findings)
        flagged_sigs.extend(opcode_sigs)

        findings.extend(_detect_erc4626_and_precision_from_diff(diff))

        return self._build_report(
            target_name=target,
            findings=findings,
            flagged_signatures=flagged_sigs,
            contract_address=contract_address,
            block_number=block_number,
        )

    def _build_report(
        self,
        *,
        target_name: str,
        findings: list[SolidityFinding],
        flagged_signatures: list[str],
        contract_address: str | None,
        block_number: int | None,
    ) -> DiffAnalysisReport:
        deduped = _dedupe_findings(findings)
        unique_sigs = tuple(dict.fromkeys(s for s in flagged_signatures if s.strip()))
        wake = any(f.severity in (Severity.CRITICAL, Severity.HIGH) for f in deduped)
        if not deduped:
            summary = f"[{target_name}] No high-severity deterministic diff anomalies detected."
        else:
            classes = ", ".join(sorted({f.finding_class.value for f in deduped}))
            summary = (
                f"[{target_name}] {len(deduped)} finding(s) detected ({classes}); "
                f"wake_human={wake}; auto_submit=DISABLED."
            )
        return DiffAnalysisReport(
            target_name=target_name,
            findings=deduped,
            wake_human=wake,
            summary=summary,
            contract_address=contract_address,
            block_number=block_number,
            auto_submit_allowed=False,
            flagged_signatures=unique_sigs,
        )

    def generate_foundry_poc_scaffold(
        self,
        report: DiffAnalysisReport,
        *,
        proxy_address: str,
        block_number: int,
        rpc_env_var: str = "ETH_RPC_URL",
        output_dir: Path | str | None = None,
    ) -> FoundryScaffold:
        """Generate a compilable local Foundry mainnet-fork invariant verification test scaffold.

        Normalizes `proxy_address` to lowercase `address(0x...)` so `solc` never rejects
        non-checksummed mixed-case addresses, defaults `rpc_env_var` to `ETH_RPC_URL`,
        and auto-generates minimal `interface ITarget` stubs from flagged function signatures.
        NEVER sends transactions to live networks and NEVER submits reports.
        """
        addr = validate_evm_address(proxy_address, "proxy_address")
        norm_addr = addr.lower()
        blk = validate_positive_int(block_number, "block_number")
        env_var = validate_non_empty_str(rpc_env_var, "rpc_env_var", max_len=64)
        if not _ENV_VAR_RE.match(env_var):
            raise ValidationError(
                f"rpc_env_var must match ^[A-Z][A-Z0-9_]{{1,63}}$, got {env_var!r}"
            )

        safe_target = _SAFE_IDENT_RE.sub("_", report.target_name).strip("_") or "Target"
        if safe_target[0].isdigit():
            safe_target = f"T_{safe_target}"
        contract_name = f"PoC_{safe_target}Test"
        rel_path = f"test/PoC_{safe_target}.t.sol"

        finding_lines = [
            f"    // - [{f.severity.value.upper()}] {f.finding_class.value}: {f.title}"
            for f in report.findings
        ] or ["    // - [INFO] Manual invariant check scaffold (no static findings attached)"]
        findings_comment = "\n".join(finding_lines)
        interface_stubs = "\n".join(_build_interface_stubs(report))

        solidity_source = (
            "// SPDX-License-Identifier: MIT\n"
            "// HUMAN REVIEW REQUIRED — AUTO-SUBMIT PERMANENTLY DISABLED.\n"
            "// Local mainnet-fork invariant verification scaffold for security review.\n"
            "pragma solidity ^0.8.24;\n\n"
            'import "forge-std/Test.sol";\n\n'
            "interface ITarget {\n"
            f"{interface_stubs}\n"
            "}\n\n"
            f"contract {contract_name} is Test {{\n"
            f"    address internal constant TARGET = address({norm_addr});\n"
            "    ITarget internal constant TARGET_IFACE = ITarget(TARGET);\n"
            f"    uint256 internal constant FORK_BLOCK = {blk};\n"
            f"    bytes32 internal constant EIP1967_IMPL_SLOT = {ERC1967_IMPLEMENTATION_SLOT};\n\n"
            '    address internal auditor = makeAddr("auditor");\n'
            "    uint256 internal targetBalanceBefore;\n"
            "    bytes32 internal implSlotBefore;\n"
            "    bytes32 internal storageSlot0Before;\n\n"
            "    function setUp() public {\n"
            f'        vm.createSelectFork(vm.envString("{env_var}"), FORK_BLOCK);\n'
            "        targetBalanceBefore = TARGET.balance;\n"
            "        implSlotBefore = vm.load(TARGET, EIP1967_IMPL_SLOT);\n"
            "        storageSlot0Before = vm.load(TARGET, bytes32(uint256(0)));\n"
            "    }\n\n"
            "    /// @notice Deterministic static findings flagged for human fork verification:\n"
            f"{findings_comment}\n"
            "    function test_verifyInvariantOnPinnedFork() public {\n"
            "        // Snapshot invariants before exercising protocol state transition.\n"
            "        uint256 auditorBalanceBefore = auditor.balance;\n"
            "        vm.startPrank(auditor);\n\n"
            "        // HUMAN AUDITOR TODO:\n"
            "        // 1. Inspect auto-generated ITarget stubs and refine ABI types if needed.\n"
            "        // 2. Call the target entrypoint / upgrade path under test via TARGET_IFACE.\n"
            "        // 3. Assert whether the protocol invariant holds or breaks on this fork.\n"
            "        assertTrue(address(TARGET_IFACE) == TARGET);\n\n"
            "        vm.stopPrank();\n\n"
            "        // Baseline invariant assertions (storage & balance conservation):\n"
            "        assertEq(\n"
            "            vm.load(TARGET, EIP1967_IMPL_SLOT),\n"
            "            implSlotBefore,\n"
            '            "impl slot changed"\n'
            "        );\n"
            "        assertEq(\n"
            "            vm.load(TARGET, bytes32(uint256(0))),\n"
            "            storageSlot0Before,\n"
            '            "slot0 mutated"\n'
            "        );\n"
            '        assertLe(auditor.balance, auditorBalanceBefore, "balance gain");\n'
            '        assertGe(TARGET.balance, targetBalanceBefore, "target drained");\n'
            "    }\n"
            "}\n"
        )

        written_path: Path | None = None
        if output_dir is not None:
            dest = validate_safe_path(output_dir, rel_path)
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(solidity_source, encoding="utf-8", newline="\n")
            written_path = dest

        return FoundryScaffold(
            relative_path=rel_path,
            contract_name=contract_name,
            solidity_source=solidity_source,
            forge_command=f"forge test --match-path {rel_path} -vvv",
            written_path=written_path,
            auto_submit_allowed=False,
        )


# ---------------------------------------------------------------------------
# Live Pollers: GitHubDiffPoller & EvmProxyUpgradePoller (stdlib + injectable)
# ---------------------------------------------------------------------------

HttpTransport = Callable[[str, dict[str, str], float], tuple[int, dict[str, str], bytes]]
JsonRpcTransport = Callable[[str, dict[str, Any], float], dict[str, Any]]


def _validate_http_url(url: str, name: str) -> str:
    cleaned = validate_non_empty_str(url, name, max_len=2048)
    parsed = urllib.parse.urlparse(cleaned)
    if parsed.scheme not in ("http", "https") or not parsed.netloc:
        raise ValidationError(f"{name} must be a valid http(s) URL, got {cleaned!r}")
    return cleaned


def _default_http_transport(
    url: str, headers: dict[str, str], timeout_s: float
) -> tuple[int, dict[str, str], bytes]:
    safe_url = _validate_http_url(url, "url")
    safe_headers = {
        sanitize_header_value(k, "header_key"): sanitize_header_value(v, f"header[{k}]")
        for k, v in headers.items()
    }
    req = urllib.request.Request(safe_url, headers=safe_headers, method="GET")  # noqa: S310
    try:
        with urllib.request.urlopen(req, timeout=timeout_s) as resp:  # noqa: S310
            resp_headers = {k.lower(): v for k, v in resp.headers.items()}
            return int(resp.status), resp_headers, resp.read()
    except urllib.error.HTTPError as exc:
        resp_headers = {k.lower(): v for k, v in exc.headers.items()} if exc.headers else {}
        body = exc.read() if exc.fp is not None else b""
        return int(exc.code), resp_headers, body


def _default_jsonrpc_transport(
    rpc_url: str, payload: dict[str, Any], timeout_s: float
) -> dict[str, Any]:
    safe_url = _validate_http_url(rpc_url, "rpc_url")
    body = json.dumps(payload, allow_nan=False).encode("utf-8")
    req = urllib.request.Request(  # noqa: S310
        safe_url,
        data=body,
        headers={
            "Content-Type": "application/json",
            "User-Agent": "diffguard-verify-evm-poller",
        },
        method="POST",
    )
    with urllib.request.urlopen(req, timeout=timeout_s) as resp:  # noqa: S310
        data = json.loads(resp.read().decode("utf-8"))
    if not isinstance(data, dict):
        raise RuntimeError(f"Unexpected JSON-RPC response type: {type(data).__name__}")
    return data


def _extract_solidity_diff_only(full_diff: str) -> str:
    """Filter a multi-file git diff down to `.sol` file patches only."""
    sol_sections: list[str] = []
    keep = False
    has_diff_git = "diff --git " in full_diff
    if not has_diff_git:
        return full_diff
    for line in full_diff.splitlines():
        if line.startswith("diff --git "):
            parts = line.split()
            keep = bool(parts and parts[-1].lower().endswith(".sol"))
        if keep:
            sol_sections.append(line)
    return "\n".join(sol_sections)


def _parse_rate_limit_remaining(headers: dict[str, str]) -> int | None:
    for k, v in headers.items():
        if k.lower() == "x-ratelimit-remaining":
            try:
                return int(str(v).strip())
            except ValueError:
                return None
    return None


def _get_header_ci(headers: dict[str, str], key: str) -> str:
    target = key.lower()
    for k, v in headers.items():
        if k.lower() == target:
            return str(v).strip()
    return ""


class GitHubDiffPoller:
    """Polls GitHub commits & `.diff` payloads with ETag caching, auth, and rate-limit guard."""

    def __init__(
        self,
        *,
        token: str | None = None,
        state_store: AlertStateStore | None = None,
        watcher: Web3DiffWatcher | None = None,
        transport: HttpTransport | None = None,
        timeout_s: float = 15.0,
        min_rate_limit_remaining: int = 10,
        api_base_url: str = "https://api.github.com",
    ) -> None:
        raw_token = token if token is not None else os.environ.get("GITHUB_TOKEN", "")
        self._token = (
            sanitize_header_value(raw_token, "GITHUB_TOKEN") if raw_token.strip() else ""
        )
        self._state = state_store
        self._watcher = watcher or Web3DiffWatcher()
        self._transport = transport or _default_http_transport
        self._timeout_s = validate_finite_float(
            timeout_s, "timeout_s", min_value=0.1, max_value=120.0
        )
        self._min_rate_limit = validate_positive_int(
            min_rate_limit_remaining, "min_rate_limit_remaining", min_value=0, max_value=5000
        )
        self._api_base = _validate_http_url(api_base_url, "api_base_url").rstrip("/")

    def _base_headers(self, accept: str) -> dict[str, str]:
        headers = {
            "Accept": sanitize_header_value(accept, "Accept"),
            "User-Agent": "diffguard-verify-watcher",
            "X-GitHub-Api-Version": "2022-11-28",
        }
        if self._token:
            headers["Authorization"] = f"Bearer {self._token}"
        return headers

    def poll_repo(
        self,
        owner: str,
        repo: str,
        *,
        branch: str | None = None,
        max_commits: int = 5,
    ) -> GitHubPollResult:
        """Poll recent commits for `owner/repo`, fetch `.diff` patches, and dedupe alerts."""
        own = validate_non_empty_str(owner, "owner", max_len=100)
        rep = validate_non_empty_str(repo, "repo", max_len=100)
        if not _GITHUB_SLUG_RE.match(own) or not _GITHUB_SLUG_RE.match(rep):
            raise ValidationError(f"Invalid GitHub owner/repo: {own!r}/{rep!r}")
        limit = validate_positive_int(max_commits, "max_commits", min_value=1, max_value=50)
        slug = f"{own}/{rep}"

        last_sha: str | None = None
        cached_etag: str | None = None
        if self._state is not None:
            last_sha, cached_etag = self._state.get_repo_cursor(slug)

        query_params: dict[str, str] = {"per_page": str(limit)}
        if branch is not None:
            query_params["sha"] = validate_non_empty_str(branch, "branch", max_len=128)
        commits_url = (
            f"{self._api_base}/repos/{own}/{rep}/commits?"
            f"{urllib.parse.urlencode(query_params)}"
        )
        headers = self._base_headers("application/vnd.github+json")
        if cached_etag:
            headers["If-None-Match"] = sanitize_header_value(cached_etag, "If-None-Match")

        status_code, resp_headers, body = self._transport(commits_url, headers, self._timeout_s)
        remaining = _parse_rate_limit_remaining(resp_headers)
        new_etag = _get_header_ci(resp_headers, "etag") or (cached_etag or "")

        if status_code == 304:
            return GitHubPollResult(
                repo=slug,
                status="not_modified",
                new_commits_checked=0,
                reports=(),
                etag=new_etag,
                rate_limit_remaining=remaining,
                latest_sha=last_sha,
            )

        if status_code in (403, 429) or (
            remaining is not None and remaining < self._min_rate_limit
        ):
            return GitHubPollResult(
                repo=slug,
                status="rate_limited",
                new_commits_checked=0,
                reports=(),
                etag=new_etag,
                rate_limit_remaining=remaining,
                latest_sha=last_sha,
            )

        if status_code != 200:
            raise RuntimeError(f"GitHub commits API failed ({status_code}) for {slug}")

        commits = json.loads(body.decode("utf-8"))
        if not isinstance(commits, list):
            raise RuntimeError(f"Unexpected GitHub commits payload for {slug}")

        new_shas: list[str] = []
        for entry in commits:
            if not isinstance(entry, dict):
                continue
            sha = entry.get("sha")
            if not isinstance(sha, str) or not sha.strip():
                continue
            if last_sha and sha == last_sha:
                break
            new_shas.append(sha)

        if not new_shas:
            if self._state is not None and last_sha:
                self._state.set_repo_cursor(slug, last_sha, new_etag)
            return GitHubPollResult(
                repo=slug,
                status="ok",
                new_commits_checked=0,
                reports=(),
                etag=new_etag,
                rate_limit_remaining=remaining,
                latest_sha=last_sha,
            )

        reports: list[DiffAnalysisReport] = []
        checked = 0
        rate_limited = False
        latest_processed_sha: str | None = None

        # Process oldest -> newest so cursor advances monotonically
        for sha in reversed(new_shas):
            if remaining is not None and remaining < self._min_rate_limit:
                rate_limited = True
                break
            diff_url = f"{self._api_base}/repos/{own}/{rep}/commits/{sha}"
            d_headers = self._base_headers("application/vnd.github.v3.diff")
            d_status, d_resp_headers, d_body = self._transport(
                diff_url, d_headers, self._timeout_s
            )
            rem = _parse_rate_limit_remaining(d_resp_headers)
            if rem is not None:
                remaining = rem
            if d_status in (403, 429):
                rate_limited = True
                break
            if d_status != 200:
                raise RuntimeError(f"GitHub commit diff failed ({d_status}) for {slug}@{sha}")

            checked += 1
            latest_processed_sha = sha
            sol_diff = _extract_solidity_diff_only(d_body.decode("utf-8", errors="replace"))
            if not sol_diff.strip():
                continue

            target_label = f"{slug}@{sha[:12]}"
            raw_report = self._watcher.analyze_diff(target_name=target_label, diff_text=sol_diff)
            if self._state is not None:
                fresh = self._state.filter_new_findings(slug, raw_report.findings)
                report = self._watcher._build_report(
                    target_name=target_label,
                    findings=list(fresh),
                    flagged_signatures=list(raw_report.flagged_signatures),
                    contract_address=raw_report.contract_address,
                    block_number=raw_report.block_number,
                )
            else:
                report = raw_report
            reports.append(report)

        if self._state is not None and latest_processed_sha is not None:
            self._state.set_repo_cursor(slug, latest_processed_sha, new_etag)

        return GitHubPollResult(
            repo=slug,
            status="rate_limited" if rate_limited else "ok",
            new_commits_checked=checked,
            reports=tuple(reports),
            etag=new_etag,
            rate_limit_remaining=remaining,
            latest_sha=latest_processed_sha or last_sha,
        )


class EvmProxyUpgradePoller:
    """Stdlib JSON-RPC poller for ERC-1967 `Upgraded(address)` logs and implementation slots."""

    def __init__(
        self,
        *,
        rpc_url: str,
        chain_id: int = 1,
        state_store: AlertStateStore | None = None,
        transport: JsonRpcTransport | None = None,
        timeout_s: float = 15.0,
    ) -> None:
        self._rpc_url = _validate_http_url(rpc_url, "rpc_url")
        self._chain_id = validate_positive_int(chain_id, "chain_id")
        self._state = state_store
        self._transport = transport or _default_jsonrpc_transport
        self._timeout_s = validate_finite_float(
            timeout_s, "timeout_s", min_value=0.1, max_value=120.0
        )
        self._req_id = 0

    def _rpc(self, method: str, params: list[Any]) -> Any:
        self._req_id += 1
        payload = {
            "jsonrpc": "2.0",
            "id": self._req_id,
            "method": method,
            "params": params,
        }
        resp = self._transport(self._rpc_url, payload, self._timeout_s)
        if not isinstance(resp, dict):
            raise RuntimeError(f"Invalid JSON-RPC response for {method}")
        if "error" in resp and resp["error"] is not None:
            raise RuntimeError(f"JSON-RPC error in {method}: {resp['error']}")
        if "result" not in resp:
            raise RuntimeError(f"Missing JSON-RPC result for {method}")
        return resp["result"]

    def get_latest_block(self) -> int:
        return _parse_block_number(self._rpc("eth_blockNumber", []))

    def get_implementation_address(
        self, proxy_address: str, *, block_tag: str = "latest"
    ) -> str | None:
        proxy = validate_evm_address(proxy_address, "proxy_address")
        tag = validate_non_empty_str(block_tag, "block_tag", max_len=32)
        word = self._rpc("eth_getStorageAt", [proxy, ERC1967_IMPLEMENTATION_SLOT, tag])
        addr = _extract_address_from_word(word, "eth_getStorageAt", allow_zero=True)
        if addr.lower() == "0x" + "0" * 40:
            return None
        return addr

    def poll_upgrades(
        self,
        *,
        proxy_addresses: list[str] | tuple[str, ...] | None = None,
        from_block: int | None = None,
        to_block: int | None = None,
        resolve_previous_impl: bool = True,
    ) -> list[ProxyUpgradeEvent]:
        """Poll `eth_getLogs` for ERC-1967 upgrades and persist block cursor + event dedupe."""
        end_block = (
            validate_positive_int(to_block, "to_block")
            if to_block is not None
            else self.get_latest_block()
        )
        if from_block is not None:
            start_block = validate_positive_int(from_block, "from_block")
        elif self._state is not None:
            last = self._state.get_chain_cursor(self._chain_id)
            start_block = (last + 1) if last is not None else end_block
        else:
            start_block = end_block

        if start_block > end_block:
            return []

        log_filter: dict[str, Any] = {
            "fromBlock": hex(start_block),
            "toBlock": hex(end_block),
            "topics": [ERC1967_UPGRADED_TOPIC],
        }
        if proxy_addresses:
            validated_addrs = [
                validate_evm_address(a, f"proxy_addresses[{i}]")
                for i, a in enumerate(proxy_addresses)
            ]
            log_filter["address"] = validated_addrs

        raw_logs = self._rpc("eth_getLogs", [log_filter])
        if not isinstance(raw_logs, list):
            raise RuntimeError("eth_getLogs returned non-list result")

        events: list[ProxyUpgradeEvent] = []
        for log in raw_logs:
            base_evt = parse_erc1967_upgraded_log(log, chain_id=self._chain_id)
            old_impl: str | None = None
            if resolve_previous_impl and base_evt.block_number > 1:
                try:
                    old_impl = self.get_implementation_address(
                        base_evt.proxy_address,
                        block_tag=hex(base_evt.block_number - 1),
                    )
                except (RuntimeError, ValidationError):
                    old_impl = None
            evt = ProxyUpgradeEvent(
                proxy_address=base_evt.proxy_address,
                new_implementation=base_evt.new_implementation,
                block_number=base_evt.block_number,
                tx_hash=base_evt.tx_hash,
                chain_id=self._chain_id,
                old_implementation=old_impl,
            )
            if self._state is not None:
                evt_hash = hashlib.sha256(
                    f"erc1967|{evt.chain_id}|{evt.proxy_address.lower()}|"
                    f"{evt.new_implementation.lower()}|{evt.tx_hash.lower()}".encode()
                ).hexdigest()
                is_new = self._state.mark_finding_seen(
                    evt_hash,
                    target_name=evt.proxy_address,
                    finding_class="erc1967_proxy_upgrade",
                    title=f"Upgrade {evt.proxy_address} -> {evt.new_implementation}",
                )
                if not is_new:
                    continue
            events.append(evt)

        if self._state is not None:
            self._state.set_chain_cursor(self._chain_id, end_block)
        return events
