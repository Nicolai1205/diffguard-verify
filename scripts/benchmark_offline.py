"""Offline reproducible verification benchmark for diffguard-verify (zero network calls)."""

from __future__ import annotations

import json
import time
from datetime import UTC, datetime

from diffguard_verify.evm_diff_watcher import Severity, Web3DiffWatcher
from diffguard_verify.fuzz_triage import PatchRewardsFuzzer, SourceLanguage

CORPUS: list[tuple[str, bool, str, str]] = [
    (
        "storage_slot_insertion",
        True,
        "contract Vault {\n    uint256 public totalAssets;\n    address public owner;\n}\n",
        (
            "contract Vault {\n    address public guardian;\n"
            "    uint256 public totalAssets;\n    address public owner;\n}\n"
        ),
    ),
    (
        "removed_reentrancy_guard",
        True,
        (
            "contract Pool {\n    function withdraw(uint256 a) external nonReentrant {\n"
            "        _send(a);\n    }\n}\n"
        ),
        (
            "contract Pool {\n    function withdraw(uint256 a) external {\n"
            "        _send(a);\n    }\n}\n"
        ),
    ),
    (
        "inline_yul_delegatecall",
        True,
        (
            "contract Proxy {\n    function exec(address t, bytes memory d) external {\n"
            "        (bool ok,) = t.staticcall(d);\n    }\n}\n"
        ),
        (
            "contract Proxy {\n    function exec(address t, bytes memory d) external {\n"
            "        assembly { pop(delegatecall(gas(), t, add(d, 32), mload(d), 0, 0)) }\n"
            "    }\n}\n"
        ),
    ),
    (
        "safe_append_only_upgrade",
        False,
        "contract Vault {\n    uint256 public totalAssets;\n    uint256[49] private __gap;\n}\n",
        (
            "contract Vault {\n    uint256 public totalAssets;\n"
            "    uint256 public feeBps;\n    uint256[48] private __gap;\n}\n"
        ),
    ),
    (
        "safe_comment_only_change",
        False,
        "contract Token {\n    function mint() external onlyOwner {}\n}\n",
        (
            "contract Token {\n    // removed nonReentrant? comment only\n"
            "    function mint() external onlyOwner {}\n}\n"
        ),
    ),
]


def main() -> None:
    watcher = Web3DiffWatcher()
    t0 = time.perf_counter()
    tp = fp = tn = fn = 0
    for name, expected_risk, old_s, new_s in CORPUS:
        rep = watcher.analyze_upgrade_sources(
            target_name=name, before_source=old_s, after_source=new_s
        )
        flagged = any(f.severity in (Severity.CRITICAL, Severity.HIGH) for f in rep.findings)
        if expected_risk and flagged:
            tp += 1
        elif expected_risk and not flagged:
            fn += 1
        elif not expected_risk and flagged:
            fp += 1
        else:
            tn += 1
    diff_ms = (time.perf_counter() - t0) * 1000.0

    sample_c = (
        "int parse_frame(const unsigned char *buf, size_t len) {\n"
        "  char tmp[64];\n"
        "  memcpy(tmp, buf, len);\n"
        "  return tmp[0];\n"
        "}\n"
    )
    t1 = time.perf_counter()
    ranked = PatchRewardsFuzzer().rank_targets(
        source_code=sample_c, file_path="parser.c", language=SourceLanguage.C
    )[:5]
    fuzz_ms = (time.perf_counter() - t1) * 1000.0

    out = {
        "timestamp_utc": datetime.now(tz=UTC).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "solidity_corpus_cases": len(CORPUS),
        "true_positives": tp,
        "false_positives": fp,
        "true_negatives": tn,
        "false_negatives": fn,
        "solidity_diff_total_ms": round(diff_ms, 3),
        "fuzz_ranker_candidates": len(ranked),
        "fuzz_ranker_top_score": ranked[0].priority_score if ranked else 0.0,
        "fuzz_ranker_ms": round(fuzz_ms, 3),
    }
    print(json.dumps(out, indent=2))
    assert fn == 0 and fp == 0, f"Unexpected corpus mismatch: {out}"
    assert len(ranked) >= 1


if __name__ == "__main__":
    main()
