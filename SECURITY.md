# Security Policy

## Scope & Defensive-Only Guarantee

`diffguard-verify` is a strictly defensive static-analysis, diff-verification, and fuzz-harness triage tool.

- **No automated external submission:** `AUTO_SUBMIT_ENABLED` is hard-locked to `False` (`AutoSubmitBlockedError` raises unconditionally if automated disclosure submission is attempted).
- **No exploit payload generation:** Generated Foundry invariant tests and libFuzzer/cargo-fuzz harnesses are verification scaffolds intended for local CI testing and human maintainer review only.
- **Zero telemetry:** All static analysis runs locally with Python 3.12 stdlib only.

## Reporting a Vulnerability

Please report security issues in `diffguard-verify` privately through GitHub Security Advisories (`Security -> Advisories -> Report a vulnerability`) rather than opening a public issue.
