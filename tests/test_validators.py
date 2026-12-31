"""Boundary validation tests for diffguard_verify.validators."""

from __future__ import annotations

from pathlib import Path

import pytest

from diffguard_verify.validators import (
    ValidationError,
    sanitize_header_value,
    validate_evm_address,
    validate_finite_float,
    validate_non_empty_str,
    validate_positive_int,
    validate_safe_path,
)


def test_boundary_validators_reject_invalid_inputs(tmp_path: Path) -> None:
    for bad in (True, False, None, float("nan"), float("inf"), float("-inf"), "123"):
        with pytest.raises(ValidationError):
            validate_finite_float(bad, "x")
    with pytest.raises(ValidationError):
        validate_positive_int(True, "n")
    with pytest.raises(ValidationError):
        sanitize_header_value("ok\r\nX-Injected: 1")
    with pytest.raises(ValidationError):
        validate_evm_address("0x" + "0" * 40)
    with pytest.raises(ValidationError):
        validate_non_empty_str("bad\x07bell", "s", allow_newlines=True)
    for bad_path in ("../escape.txt", "foo.txt:ads", "CON.txt"):
        with pytest.raises(ValidationError):
            validate_safe_path(tmp_path, bad_path)
    safe = validate_safe_path(tmp_path, "nested/file.json")
    assert str(safe).startswith(str(tmp_path.resolve()))
