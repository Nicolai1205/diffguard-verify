# diffguard-verify

Zero-dependency Python 3.12 static verifier for EVM smart-contract upgrades (ERC-1967 / EIP-1822 / ERC-7201 / inline Yul) and C/C++/Rust OSS-Fuzz reachability triage.

## Why this exists

Standard Solidity diff reviews and regex scanners routinely miss three concrete failure classes:

1. **String/comment false positives:** Naive line-diff rules flag `nonReentrant` or `delegatecall` changes inside comments and revert strings. `diffguard-verify` strips comments and string literals before rule evaluation.
2. **Storage-layout & inline Yul blind spots:** Inserting a state variable before an existing slot (without consuming `__gap`), shifting an ERC-7201 `@custom:storage-location` namespace, or adding inline assembly `sstore`/`delegatecall` silently corrupts proxy state across upgrades.
3. **Unprioritized C/C++/Rust parser fuzz targets:** Combining AST/parser heuristics (`memcpy`, pointer arithmetic, `unsafe` blocks, recursion) with Google OSS-Fuzz Fuzz Introspector reachability data focuses human defender time on complex, low-coverage functions first.

## Quickstart

```bash
pip install -e ".[dev]"
pytest -v
python scripts/benchmark_offline.py
```

CLI usage:

```bash
diffguard-verify diff-sol old_vault.sol new_vault.sol --protocol Vault
diffguard-verify rank-fuzz ./path/to/c-or-rust-repo --top 10
```

## Architecture

- `src/diffguard_verify/evm_diff_watcher.py` — comment/string-aware Solidity diff analyzer, ERC-1967/UUPS RPC slot poller, GitHub release poller, SQLite WAL state deduplication, and Foundry invariant test scaffold generator.
- `src/diffguard_verify/fuzz_triage.py` — C/C++/Rust parser target ranker, OSS-Fuzz Introspector client, libFuzzer / `cargo-fuzz` harness generator, and local sanitizer regression verifier.
- `src/diffguard_verify/validators.py` — strict boundary validation (rejects `bool`, `NaN`, `Inf`, header CRLF injection, path traversal, and invalid EVM addresses).

## Non-Goals & Known Limitations

- **Not a full SMT / formal verifier:** Heuristic AST/layout analysis catches common upgrade regressions fast with zero external binaries, but does not replace Halmos, Certora, or full Foundry invariant suites.
- **Defensive local verification only:** `AUTO_SUBMIT_ENABLED` is hard-locked to `False`. The tool never submits external advisories or executes live transactions.
- **Single-node SQLite state:** Designed for single-operator CI and local monitoring daemons, not distributed multi-writer clusters.

## License

Apache-2.0. See [LICENSE](LICENSE).
