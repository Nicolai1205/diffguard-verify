"""Unit and adversarial regression tests for diffguard-verify."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

import pytest

from diffguard_verify import (
    AUTO_SUBMIT_ENABLED,
    ERC1967_IMPLEMENTATION_SLOT,
    ERC1967_UPGRADED_TOPIC,
    EVM_CHAIN_IDS,
    AlertStateStore,
    AutoSubmitBlockedError,
    CoverageStat,
    DiffAnalysisReport,
    EvmProxyUpgradePoller,
    FindingClass,
    FuzzIntrospectorClient,
    GitHubDiffPoller,
    PatchRewardsFuzzer,
    Severity,
    SourceLanguage,
    Web3DiffWatcher,
    parse_erc1967_upgraded_log,
    parse_fuzz_introspector_summary,
)
from diffguard_verify.validators import ValidationError

PROXY_ADDR = "0x1111111111111111111111111111111111111111"
IMPL_ADDR = "0x2222222222222222222222222222222222222222"
OLD_IMPL_ADDR = "0x3333333333333333333333333333333333333333"
TX_HASH = "0x" + "ab" * 32


# ---------------------------------------------------------------------------
# 1. Web3DiffWatcher & ERC-1967 Proxy Upgrade Watcher (Core + All 10 Parser Fixes)
# ---------------------------------------------------------------------------


def test_web3_zero_auto_submit_hard_invariant() -> None:
    watcher = Web3DiffWatcher()
    assert AUTO_SUBMIT_ENABLED is False
    assert watcher.auto_submit_enabled is False

    with pytest.raises(AutoSubmitBlockedError):
        watcher.attempt_auto_submit(platform="external_disclosure", target="Vault")

    with pytest.raises(AutoSubmitBlockedError):
        DiffAnalysisReport(
            target_name="Vault",
            findings=(),
            wake_human=False,
            summary="attempted bypass",
            auto_submit_allowed=True,
        )


def test_parse_erc1967_upgraded_log_valid_and_invalid() -> None:
    padded_impl = "0x" + "0" * 24 + IMPL_ADDR[2:]
    event = parse_erc1967_upgraded_log(
        {
            "address": PROXY_ADDR,
            "topics": [ERC1967_UPGRADED_TOPIC, padded_impl],
            "data": "0x",
            "blockNumber": "0x1312d00",  # 20_000_000
            "transactionHash": TX_HASH,
        }
    )
    assert event.proxy_address == PROXY_ADDR
    assert event.new_implementation == IMPL_ADDR
    assert event.block_number == 20_000_000
    assert event.tx_hash == TX_HASH

    with pytest.raises(ValidationError):
        parse_erc1967_upgraded_log(
            {
                "address": PROXY_ADDR,
                "topics": ["0x" + "11" * 32, padded_impl],
                "blockNumber": 123,
                "transactionHash": TX_HASH,
            }
        )

    with pytest.raises(ValidationError):
        parse_erc1967_upgraded_log(
            {
                "address": PROXY_ADDR,
                "topics": [ERC1967_UPGRADED_TOPIC, "0x" + "0" * 64],
                "blockNumber": 123,
                "transactionHash": TX_HASH,
            }
        )

    with pytest.raises(ValidationError):
        parse_erc1967_upgraded_log(
            {
                "address": PROXY_ADDR,
                "topics": [ERC1967_UPGRADED_TOPIC, padded_impl],
                "blockNumber": True,
                "transactionHash": TX_HASH,
            }
        )


def test_web3_detects_storage_collision_and_removed_nonreentrant_and_missing_initializers() -> None:
    before_sol = """
// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

contract VaultV1 is Initializable {
    address public owner;
    uint256 public totalDeposits;
    uint256[48] private __gap;

    constructor() {
        _disableInitializers();
    }

    function initialize(address _owner) external initializer {
        owner = _owner;
    }

    function withdraw(uint256 amount) external nonReentrant onlyOwner {
        totalDeposits -= amount;
    }
}
"""
    after_sol = """
// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

contract VaultV2 is Initializable {
    uint256 public feeBps; // Inserted before owner -> storage slot 0 collision!
    address public owner;
    uint256 public totalDeposits;
    uint256[47] private __gap;

    constructor() {
        // Missing _disableInitializers()!
    }

    function initialize(address _owner) external {
        owner = _owner;
    }

    function withdraw(uint256 amount) external {
        totalDeposits -= amount;
    }
}
"""
    watcher = Web3DiffWatcher()
    report = watcher.analyze_upgrade_sources(
        target_name="VaultProxy",
        before_source=before_sol,
        after_source=after_sol,
        contract_address=PROXY_ADDR,
        block_number=21_000_000,
    )
    classes = {f.finding_class for f in report.findings}
    assert FindingClass.STORAGE_SLOT_COLLISION in classes
    assert FindingClass.REMOVED_ACCESS_OR_REENTRANCY_GUARD in classes
    assert FindingClass.MISSING_INITIALIZER in classes
    assert any(f.severity == Severity.CRITICAL for f in report.findings)
    assert report.wake_human is True
    assert report.auto_submit_allowed is False
    assert report.high_or_critical_count >= 3


def test_web3_detects_unprotected_delegatecall_selfdestruct_erc4626_and_div_before_mul() -> None:
    diff_text = """--- a/StrategyVault.sol
+++ b/StrategyVault.sol
@@ -10,12 +10,20 @@ contract StrategyVault {
-    function convertToShares(uint256 assets) public view returns (uint256) {
-        uint256 sup = totalSupply() + 10 ** _decimalsOffset();
-        return Math.mulDiv(assets, sup, totalAssets() + 1, Math.Rounding.Ceil);
-    }
+    function convertToShares(uint256 assets) public view returns (uint256) {
+        return Math.mulDiv(assets, totalSupply(), totalAssets(), Math.Rounding.Floor);
+    }
+
+    function computeFee(uint256 amount, uint256 bps) public pure returns (uint256) {
+        return amount / 10000 * bps;
+    }
+
+    function exec(address target, bytes calldata data) external {
+        (bool ok, ) = target.delegatecall(data);
+        require(ok);
+    }
+
+    function destroy(address payable to) external {
+        selfdestruct(to);
+    }
"""
    watcher = Web3DiffWatcher()
    report = watcher.analyze_diff(target_name="StrategyVault", diff_text=diff_text)
    classes = {f.finding_class for f in report.findings}
    assert FindingClass.ERC4626_ROUNDING_OR_INFLATION in classes
    assert FindingClass.DIVISION_BEFORE_MULTIPLICATION in classes
    assert FindingClass.UNPROTECTED_DELEGATECALL in classes
    assert FindingClass.UNPROTECTED_SELFDESTRUCT in classes
    assert report.wake_human is True


def test_web3_safe_upgrade_produces_zero_findings_and_no_wake() -> None:
    before_sol = """
contract SafeVault is Initializable {
    address public owner;
    uint256 public totalAssets;

    constructor() { _disableInitializers(); }

    function initialize(address _owner) external initializer {
        owner = _owner;
    }

    function execute(address target, bytes calldata data) external onlyOwner {
        (bool ok, ) = target.delegatecall(data);
        require(ok);
    }
}
"""
    after_sol = """
contract SafeVault is Initializable {
    address public owner;
    uint256 public totalAssets;
    uint256 public newAppendedSlot;

    constructor() { _disableInitializers(); }

    function initialize(address _owner) external initializer {
        owner = _owner;
    }

    function execute(address target, bytes calldata data) external onlyOwner {
        // Safe comment: a / b * c should be ignored in comments
        (bool ok, ) = target.delegatecall(data);
        require(ok);
    }
}
"""
    watcher = Web3DiffWatcher()
    report = watcher.analyze_upgrade_sources(
        target_name="SafeVault",
        before_source=before_sol,
        after_source=after_sol,
    )
    assert report.findings == ()
    assert report.wake_human is False


def test_solidity_fix1_string_literal_brace_and_multiline_block_comment_masking() -> None:
    """Fix 1: `string s = "}"` never truncates bodies & /* */ comments never false-flag."""
    watcher = Web3DiffWatcher()

    # String literal containing closing brace before delegatecall MUST still be detected!
    vuln_diff = """--- a/Router.sol
+++ b/Router.sol
@@ -1,2 +1,8 @@ contract Router {
+    function proxyExec(address target, bytes calldata data) external {
+        string memory decoy = "}";
+        (bool ok, ) = target.delegatecall(data);
+        require(ok, decoy);
+    }
"""
    rep_vuln = watcher.analyze_diff(target_name="Router", diff_text=vuln_diff)
    assert any(f.finding_class == FindingClass.UNPROTECTED_DELEGATECALL for f in rep_vuln.findings)

    # Multi-line block comment containing delegatecall & div-before-mul MUST produce ZERO findings!
    comment_diff = """--- a/Router.sol
+++ b/Router.sol
@@ -1,2 +1,10 @@ contract Router {
+    function harmless(uint256 x) external pure returns (uint256) {
+        /*
+           Legacy note:
+           target.delegatecall(data);
+           uint256 bad = x / 100 * 5;
+           selfdestruct(payable(msg.sender));
+        */
+        return x;
+    }
"""
    rep_clean = watcher.analyze_diff(target_name="Router", diff_text=comment_diff)
    assert rep_clean.findings == ()


def test_solidity_fix2_erc7201_namespaced_storage_at_depth2() -> None:
    """Fix 2: ERC-7201 @custom:storage-location structs inside contracts detect slot collisions."""
    watcher = Web3DiffWatcher()
    before_sol = """
contract ERC7201Vault {
    /// @custom:storage-location erc7201:protocol.storage.Vault
    struct VaultStorage {
        address owner;
        uint256 totalAssets;
    }
}
"""
    after_safe = """
contract ERC7201Vault {
    /// @custom:storage-location erc7201:protocol.storage.Vault
    struct VaultStorage {
        address owner;
        uint256 totalAssets;
        uint256 appendedFee;
    }
}
"""
    after_collision = """
contract ERC7201Vault {
    /// @custom:storage-location erc7201:protocol.storage.Vault
    struct VaultStorage {
        uint256 insertedBeforeOwner;
        address owner;
        uint256 totalAssets;
    }
}
"""
    assert watcher.analyze_upgrade_sources(
        target_name="ERC7201Safe", before_source=before_sol, after_source=after_safe
    ).findings == ()

    rep_bad = watcher.analyze_upgrade_sources(
        target_name="ERC7201Bad", before_source=before_sol, after_source=after_collision
    )
    collisions = [
        f for f in rep_bad.findings if f.finding_class == FindingClass.STORAGE_SLOT_COLLISION
    ]
    assert len(collisions) >= 2  # Fix 10: all shifted slots reported, no premature break!
    assert any("erc7201:protocol.storage.Vault" in f.title for f in collisions)


def test_solidity_fix3_per_contract_storage_scoping() -> None:
    """Fix 3: Appending to ContractA never triggers a false collision with ContractB."""
    watcher = Web3DiffWatcher()
    before_sol = """
contract ContractA {
    address public owner;
    uint256 public count;
}

contract ContractB {
    address public guardian;
    uint256 public limit;
}
"""
    after_sol = """
contract ContractA {
    address public owner;
    uint256 public count;
    uint256 public appendedToA;
}

contract ContractB {
    address public guardian;
    uint256 public limit;
}
"""
    rep = watcher.analyze_upgrade_sources(
        target_name="MultiContract", before_source=before_sol, after_source=after_sol
    )
    assert rep.findings == ()


def test_solidity_fix4_address_payable_and_multiline_mapping() -> None:
    """Fix 4: `address payable` and multi-line `mapping(...)` are tracked as storage slots."""
    watcher = Web3DiffWatcher()
    before_sol = """
contract Treasury {
    address payable public feeRecipient;
    mapping(
        address =>
        mapping(uint256 => uint256)
    ) public balances;
}
"""
    after_reordered = """
contract Treasury {
    mapping(
        address =>
        mapping(uint256 => uint256)
    ) public balances;
    address payable public feeRecipient;
}
"""
    rep = watcher.analyze_upgrade_sources(
        target_name="Treasury", before_source=before_sol, after_source=after_reordered
    )
    collisions = [
        f for f in rep.findings if f.finding_class == FindingClass.STORAGE_SLOT_COLLISION
    ]
    assert len(collisions) == 2
    assert any("address payable feeRecipient" in f.title for f in collisions)


def test_solidity_fix5_diff_local_variables_never_trigger_storage_collision() -> None:
    """Fix 5: Local variables inside function bodies in unified diffs never false-flag storage."""
    watcher = Web3DiffWatcher()
    diff_with_fn_ctx = """--- a/Pool.sol
+++ b/Pool.sol
@@ -22,6 +22,6 @@ function swap(uint256 amountIn) external returns (uint256) {
-    uint256 localOld = 1;
+    uint256 localNew = 2;
     uint256 out = amountIn + localNew;
     return out;
"""
    diff_inside_contract_fn = """--- a/Pool.sol
+++ b/Pool.sol
@@ -1,9 +1,9 @@ contract Pool {
     address public owner;
     function calc(uint256 x) external pure returns (uint256) {
-        uint256 localOld = 1;
+        uint256 localNew = 2;
         return x + localNew;
     }
 }
"""
    for label, diff_txt in (
        ("PoolFnCtx", diff_with_fn_ctx),
        ("PoolInsideContract", diff_inside_contract_fn),
    ):
        rep = watcher.analyze_diff(target_name=label, diff_text=diff_txt)
        assert not any(
            f.finding_class == FindingClass.STORAGE_SLOT_COLLISION for f in rep.findings
        ), f"Unexpected storage collision for {label}: {rep.findings}"


def test_solidity_fix6_multiline_function_headers_detect_removed_modifiers() -> None:
    """Fix 6: Removed `- nonReentrant` and `- onlyRole(...)` on separate lines are caught."""
    watcher = Web3DiffWatcher()
    diff_text = """--- a/Vault.sol
+++ b/Vault.sol
@@ -30,10 +30,8 @@ contract Vault {
     function withdraw(
         uint256 amount,
         address recipient
     )
         external
-        nonReentrant
-        onlyRole(ADMIN_ROLE)
     {
         _transfer(recipient, amount);
     }
"""
    rep = watcher.analyze_diff(target_name="MultilineVault", diff_text=diff_text)
    removed_guard_findings = [
        f
        for f in rep.findings
        if f.finding_class == FindingClass.REMOVED_ACCESS_OR_REENTRANCY_GUARD
    ]
    assert len(removed_guard_findings) >= 1
    combined_titles = " ".join(f.title for f in removed_guard_findings)
    assert "nonReentrant" in combined_titles
    assert "onlyRole" in combined_titles


def test_solidity_fix7_oz_v5_access_guards_no_false_positives() -> None:
    """Fix 7: `_checkRole`, `_msgSender()`, `pendingOwner() == _msgSender()`, & reversed `if`."""
    watcher = Web3DiffWatcher()
    safe_oz5_sol = """
contract OzV5GuardVault {
    address public owner;

    function execRole(address target, bytes calldata data) external {
        _checkRole(DEFAULT_ADMIN_ROLE);
        (bool ok, ) = target.delegatecall(data);
        require(ok);
    }

    function execMsgSender(address target, bytes calldata data) external {
        require(_msgSender() == owner, "not owner");
        (bool ok, ) = target.delegatecall(data);
        require(ok);
    }

    function execPendingOwner(address target, bytes calldata data) external {
        require(pendingOwner() == _msgSender(), "not pending");
        (bool ok, ) = target.delegatecall(data);
        require(ok);
    }

    function execReversedIf(address target, bytes calldata data) external {
        if (owner != msg.sender) revert Unauthorized();
        (bool ok, ) = target.delegatecall(data);
        require(ok);
    }
}
"""
    rep = watcher.analyze_upgrade_sources(
        target_name="OzV5GuardVault", before_source=safe_oz5_sol, after_source=safe_oz5_sol
    )
    assert rep.findings == ()


def test_solidity_fix8_yul_inline_assembly_delegatecall_detected() -> None:
    """Fix 8: Unprotected Yul `assembly { delegatecall(...) }` (no dot prefix) is caught."""
    watcher = Web3DiffWatcher()
    yul_diff = """--- a/Forwarder.sol
+++ b/Forwarder.sol
@@ -1,2 +1,9 @@ contract Forwarder {
+    function forwardRaw(address impl) external {
+        assembly {
+            calldatacopy(0, 0, calldatasize())
+            let result := delegatecall(gas(), impl, 0, calldatasize(), 0, 0)
+            if iszero(result) { revert(0, 0) }
+        }
+    }
"""
    rep = watcher.analyze_diff(target_name="Forwarder", diff_text=yul_diff)
    assert any(f.finding_class == FindingClass.UNPROTECTED_DELEGATECALL for f in rep.findings)


def test_solidity_fix9_interface_and_abstract_contract_excluded_from_disable_initializers() -> None:
    """Fix 9: `interface` and `abstract contract` never trigger missing `_disableInitializers()`."""
    watcher = Web3DiffWatcher()
    non_deployable = """
interface IVault {
    function initialize(address owner) external;
}

abstract contract BaseUpgradeableVault is Initializable {
    function initialize(address owner) external initializer {
        // Base implementation; concrete subclass locks constructor
    }
}
"""
    rep = watcher.analyze_upgrade_sources(
        target_name="AbstractBase", before_source=non_deployable, after_source=non_deployable
    )
    assert not any(f.finding_class == FindingClass.MISSING_INITIALIZER for f in rep.findings)
    assert rep.findings == ()


def test_solidity_fix10_no_premature_break_reports_all_bugs_in_diff() -> None:
    """Fix 10: Multiple div-before-mul lines and multiple storage collisions are ALL reported."""
    watcher = Web3DiffWatcher()
    multi_div_diff = """--- a/MathLib.sol
+++ b/MathLib.sol
@@ -1,2 +1,9 @@ contract MathLib {
+    function fees(uint256 a, uint256 b, uint256 bps) external pure returns (uint256, uint256) {
+        uint256 f1 = a / 10000 * bps;
+        uint256 f2 = b / 10000 * bps;
+        return (f1, f2);
+    }
"""
    rep = watcher.analyze_diff(target_name="MathLib", diff_text=multi_div_diff)
    div_findings = [
        f
        for f in rep.findings
        if f.finding_class == FindingClass.DIVISION_BEFORE_MULTIPLICATION
    ]
    assert len(div_findings) == 2


def test_web3_foundry_poc_scaffold_generation_defaults_normalization_and_stubs(
    tmp_path: Path,
) -> None:
    watcher = Web3DiffWatcher()
    diff_text = """--- a/Pool.sol
+++ b/Pool.sol
@@ -5,3 +5,7 @@ contract Pool {
-    function sweep(address to) external onlyOwner {
+    function sweep(address to) external {
     }
+    function exec(address target, bytes calldata data) external {
+        (bool ok, ) = target.delegatecall(data);
+        require(ok);
+    }
"""
    report = watcher.analyze_diff(target_name="Lending Pool-v2!", diff_text=diff_text)

    # Explicit rpc_env_var still works (backward compat)
    scaffold = watcher.generate_foundry_poc_scaffold(
        report,
        proxy_address=PROXY_ADDR,
        block_number=21_450_123,
        rpc_env_var="MAINNET_RPC_URL",
        output_dir=tmp_path,
    )
    assert scaffold.relative_path == "test/PoC_Lending_Pool_v2.t.sol"
    assert scaffold.contract_name == "PoC_Lending_Pool_v2Test"
    assert scaffold.written_path is not None and scaffold.written_path.exists()
    assert scaffold.auto_submit_allowed is False
    assert "FORK_BLOCK = 21450123" in scaffold.solidity_source
    assert PROXY_ADDR in scaffold.solidity_source
    assert ERC1967_IMPLEMENTATION_SLOT in scaffold.solidity_source
    assert "vm.createSelectFork" in scaffold.solidity_source
    assert "AUTO-SUBMIT PERMANENTLY DISABLED" in scaffold.solidity_source
    assert scaffold.forge_command.startswith("forge test --match-path test/PoC_")
    assert "interface ITarget {" in scaffold.solidity_source
    assert "function sweep(address to) external;" in scaffold.solidity_source
    assert (
        "function exec(address target, bytes calldata data) external;"
        in scaffold.solidity_source
    )

    # Default rpc_env_var is ETH_RPC_URL and mixed-case non-checksummed address is normalized
    mixed_addr = "0xAbCdEf0123456789aBcDeF0123456789AbCdEf01"
    default_scaffold = watcher.generate_foundry_poc_scaffold(
        report,
        proxy_address=mixed_addr,
        block_number=21_450_123,
    )
    assert 'vm.envString("ETH_RPC_URL")' in default_scaffold.solidity_source
    assert f"address({mixed_addr.lower()})" in default_scaffold.solidity_source

    with pytest.raises(ValidationError):
        watcher.generate_foundry_poc_scaffold(
            report,
            proxy_address=PROXY_ADDR,
            block_number=21_450_123,
            rpc_env_var="bad;rm -rf",
        )


def test_web3_github_poller_etag_rate_limit_and_sqlite_alert_dedupe(tmp_path: Path) -> None:
    db_file = tmp_path / "alerts.sqlite3"
    diff_body = (
        b"diff --git a/contracts/Vault.sol b/contracts/Vault.sol\n"
        b"--- a/contracts/Vault.sol\n"
        b"+++ b/contracts/Vault.sol\n"
        b"@@ -10,3 +10,3 @@ contract Vault {\n"
        b"-    function withdraw(uint256 a) external nonReentrant {\n"
        b"+    function withdraw(uint256 a) external {\n"
        b"     }\n"
        b"diff --git a/README.md b/README.md\n"
        b"--- a/README.md\n"
        b"+++ b/README.md\n"
        b"@@ -1 +1 @@\n"
        b"-old\n"
        b"+new\n"
    )

    calls: list[tuple[str, dict[str, str]]] = []
    mode = {"step": 1}

    def mock_transport(
        url: str, headers: dict[str, str], timeout_s: float
    ) -> tuple[int, dict[str, str], bytes]:
        calls.append((url, dict(headers)))
        if "/commits?" in url:
            if mode["step"] == 1:
                payload = json.dumps([{"sha": "aaa1111111111111"}]).encode("utf-8")
                return 200, {"etag": '"etag-v1"', "x-ratelimit-remaining": "4999"}, payload
            if mode["step"] == 2:
                assert headers.get("If-None-Match") == '"etag-v1"'
                return 304, {"etag": '"etag-v1"', "x-ratelimit-remaining": "4998"}, b""
            if mode["step"] == 3:
                payload = json.dumps(
                    [{"sha": "bbb2222222222222"}, {"sha": "aaa1111111111111"}]
                ).encode("utf-8")
                return 200, {"etag": '"etag-v2"', "x-ratelimit-remaining": "4997"}, payload
            return 200, {"etag": '"etag-v3"', "x-ratelimit-remaining": "3"}, b"[]"
        return 200, {"x-ratelimit-remaining": "4996"}, diff_body

    with AlertStateStore(db_file) as store:
        poller = GitHubDiffPoller(
            token="ghp_test_token_123",  # noqa: S106
            state_store=store,
            transport=mock_transport,
            min_rate_limit_remaining=10,
        )
        # Poll 1: detects finding, persists cursor + etag
        res1 = poller.poll_repo("acme", "vault")
        assert res1.status == "ok"
        assert res1.new_commits_checked == 1
        assert len(res1.reports) == 1
        assert len(res1.reports[0].findings) == 1
        assert res1.etag == '"etag-v1"'
        assert calls[0][1]["Authorization"] == "Bearer ghp_test_token_123"

        # Poll 2: sends If-None-Match and returns 304 not_modified
        mode["step"] = 2
        res2 = poller.poll_repo("acme", "vault")
        assert res2.status == "not_modified"
        assert res2.new_commits_checked == 0

    # Reopen SQLite store to verify cross-run persistence & alert deduplication!
    with AlertStateStore(db_file) as store2:
        last_sha, etag = store2.get_repo_cursor("acme/vault")
        assert last_sha == "aaa1111111111111"
        assert etag == '"etag-v1"'

        poller2 = GitHubDiffPoller(
            token="ghp_test_token_123",  # noqa: S106
            state_store=store2,
            transport=mock_transport,
            min_rate_limit_remaining=10,
        )
        # Poll 3: new commit with identical finding -> deduplicated to 0 findings!
        mode["step"] = 3
        res3 = poller2.poll_repo("acme", "vault")
        assert res3.status == "ok"
        assert res3.new_commits_checked == 1
        assert res3.reports[0].findings == ()
        assert res3.reports[0].wake_human is False

        # Poll 4: low X-RateLimit-Remaining triggers rate_limited guard
        mode["step"] = 4
        res4 = poller2.poll_repo("acme", "vault")
        assert res4.status == "rate_limited"
        assert res4.rate_limit_remaining == 3

    # CRLF header injection blocked
    with pytest.raises(ValidationError):
        GitHubDiffPoller(token="bad\r\nX-Evil: 1")  # noqa: S106


def test_web3_evm_proxy_upgrade_poller_multi_chain_and_dedupe(tmp_path: Path) -> None:
    db_file = tmp_path / "evm_state.sqlite3"
    padded_new = "0x" + "0" * 24 + IMPL_ADDR[2:]
    padded_old = "0x" + "0" * 24 + OLD_IMPL_ADDR[2:]

    def mock_rpc(url: str, payload: dict[str, Any], timeout_s: float) -> dict[str, Any]:
        method = payload["method"]
        if method == "eth_blockNumber":
            return {"jsonrpc": "2.0", "id": payload["id"], "result": hex(250_000_010)}
        if method == "eth_getLogs":
            return {
                "jsonrpc": "2.0",
                "id": payload["id"],
                "result": [
                    {
                        "address": PROXY_ADDR,
                        "topics": [ERC1967_UPGRADED_TOPIC, padded_new],
                        "data": "0x",
                        "blockNumber": hex(250_000_005),
                        "transactionHash": TX_HASH,
                    }
                ],
            }
        if method == "eth_getStorageAt":
            assert payload["params"][1] == ERC1967_IMPLEMENTATION_SLOT
            return {"jsonrpc": "2.0", "id": payload["id"], "result": padded_old}
        raise AssertionError(f"Unexpected RPC method: {method}")

    assert EVM_CHAIN_IDS["arbitrum"] == 42161
    assert EVM_CHAIN_IDS["hyperevm"] == 999

    with AlertStateStore(db_file) as store:
        poller = EvmProxyUpgradePoller(
            rpc_url="https://arb1.arbitrum.io/rpc",
            chain_id=EVM_CHAIN_IDS["arbitrum"],
            state_store=store,
            transport=mock_rpc,
        )
        events = poller.poll_upgrades(proxy_addresses=[PROXY_ADDR], from_block=250_000_000)
        assert len(events) == 1
        assert events[0].chain_id == 42161
        assert events[0].new_implementation == IMPL_ADDR
        assert events[0].old_implementation == OLD_IMPL_ADDR
        assert store.get_chain_cursor(42161) == 250_000_010

        # Repeat poll on same block range -> deduplicated to empty list!
        dup_events = poller.poll_upgrades(
            proxy_addresses=[PROXY_ADDR], from_block=250_000_000, to_block=250_000_010
        )
        assert dup_events == []

    # Non-http(s) URL rejected (SSRF guard)
    with pytest.raises(ValidationError):
        EvmProxyUpgradePoller(rpc_url="file:///etc/passwd")


# ---------------------------------------------------------------------------
# 2. PatchRewardsFuzzer (5 C/C++ + 3 Rust Extractor Cases + FuzzIntrospectorClient)
# ---------------------------------------------------------------------------


def test_patch_rewards_fuzzer_ranks_uncovered_high_risk_c_parser_first(tmp_path: Path) -> None:
    c_source = """
#include <stdlib.h>
#include <string.h>

static int helper_add(int a, int b) {
    return a + b;
}

int parse_packet_header(const uint8_t *buf, int len) {
    char *dst = (char *)malloc((size_t)(len * 4));
    if (!dst) return -1;
    const uint8_t *p = buf;
    for (int i = 0; i < len; i++) {
        dst[i] = (char)(*p++);
    }
    memcpy(dst, buf, (size_t)len);
    if (len > 16) {
        return parse_packet_header(buf + 4, len - 4);
    }
    free(dst);
    return 0;
}

int parse_covered_tlv(const uint8_t *buf, size_t len) {
    char tmp[64];
    memcpy(tmp, buf, len);
    return tmp[0];
}
"""
    introspector = parse_fuzz_introspector_summary(
        {
            "functions": [
                {
                    "function_name": "helper_add",
                    "file_path": "src/packet.c",
                    "cyclomatic_complexity": 1,
                    "runtime_coverage_pct": 100.0,
                    "reached_by_fuzzers": 3,
                },
                {
                    "function_name": "parse_packet_header",
                    "file_path": "src/packet.c",
                    "cyclomatic_complexity": 12,
                    "runtime_coverage_pct": 0.0,
                    "reached_by_fuzzers": 0,
                },
                {
                    "function_name": "parse_covered_tlv",
                    "file_path": "src/packet.c",
                    "cyclomatic_complexity": 4,
                    "runtime_coverage_pct": 92.0,
                    "reached_by_fuzzers": 2,
                },
            ]
        }
    )

    fuzzer = PatchRewardsFuzzer()
    ranked = fuzzer.rank_targets(
        source_code=c_source,
        file_path="src/packet.c",
        language=SourceLanguage.C,
        coverage_stats=introspector,
    )
    assert len(ranked) == 3
    top = ranked[0]
    assert top.function_name == "parse_packet_header"
    assert top.priority_score > ranked[1].priority_score > ranked[2].priority_score

    signal_categories = {s.category for s in top.signals}
    assert "unsafe_memory_copy" in signal_categories
    assert "int_cast_malloc" in signal_categories
    assert "pointer_arithmetic" in signal_categories
    assert "unchecked_loop_length" in signal_categories
    assert "recursive_descent" in signal_categories

    bundle = fuzzer.generate_harness_bundle(
        top,
        header_include="packet.h",
        output_dir=tmp_path,
    )
    assert "LLVMFuzzerTestOneInput" in bundle.harness_source
    assert "-fsanitize=fuzzer,address,undefined" in bundle.compile_command
    assert len(bundle.seed_corpus_plan) >= 5
    assert len(bundle.pr_quality_checklist) >= 5
    assert bundle.written_path is not None and bundle.written_path.exists()


def test_patch_rewards_c_cpp_extractor_all_5_complex_cases() -> None:
    """Verify all 5 C/C++ extractor cases: ptr, macros, static inline, template/method, fn-ptr."""
    cpp_source = r"""
#include <cstddef>
#include <cstdint>
#include <cstring>

// 1. Pointer directly attached to function name + closing brace inside string literal
char *parse_ptr(const uint8_t *buf, size_t len) {
    const char *decoy = "}";
    char *out = (char *)malloc((size_t)(len + 1));
    memcpy(out, buf, len);
    return out;
}

// 2. __attribute__ + OPENSSL_EXPORT / SQLITE_API export macros
__attribute__((visibility("default"))) OPENSSL_EXPORT int parse_der(
    const uint8_t *in, size_t len
) {
    char tmp[32];
    memcpy(tmp, in, len);
    return tmp[0];
}

SQLITE_API int sqlite3_parse_record(const uint8_t *p, size_t n) {
    while (n > 0) {
        p += 1;
        n -= 1;
    }
    return 0;
}

// 3. static inline helper
static inline size_t decode_varint(const uint8_t *p, size_t len) {
    size_t acc = 0;
    for (size_t i = 0; i < len; i++) {
        acc |= (*p++);
    }
    return acc;
}

// 4. C++ template + Class::method + const noexcept override
template<typename T, typename Alloc = std::allocator<T>>
T *Parser::parse_node(const uint8_t *buf, size_t len) const noexcept override {
    char scratch[64];
    memcpy(scratch, buf, len);
    return nullptr;
}

// 5. Function-pointer parameter `int (*cb)(void *, size_t)`
int parse_stream(const uint8_t *buf, size_t len, int (*cb)(void *, size_t)) {
    if (len > 0 && cb) {
        char staging[16];
        memcpy(staging, buf, len);
        return cb(staging, len);
    }
    return -1;
}
"""
    fuzzer = PatchRewardsFuzzer()
    ranked = fuzzer.rank_targets(
        source_code=cpp_source,
        file_path="src/parser.cc",
        language=SourceLanguage.CPP,
    )
    names = {c.function_name for c in ranked}
    assert "parse_ptr" in names
    assert "parse_der" in names
    assert "sqlite3_parse_record" in names
    assert "decode_varint" in names
    assert "Parser::parse_node" in names
    assert "parse_stream" in names
    assert len(names) == 6
    # Verify `parse_ptr` body was NOT truncated by `const char *decoy = "}";`
    ptr_cand = next(c for c in ranked if c.function_name == "parse_ptr")
    assert any(s.category == "unsafe_memory_copy" for s in ptr_cand.signals)


def test_patch_rewards_rust_extractor_all_3_complex_cases() -> None:
    """Verify all 3 Rust cases: `unsafe extern "C" fn`, `const fn`, nested generics + `where`."""
    rust_source = r"""
pub unsafe extern "C" fn parse_ffi(ptr: *const u8, len: usize) -> i32 {
    let decoy = r#"}"#;
    let slice = core::slice::from_raw_parts(ptr.add(0), len);
    slice.len() as i32 + decoy.len() as i32
}

pub const fn decode_header<'a>(bytes: &'a [u8]) -> usize {
    let mut idx = 0usize;
    while idx < bytes.len() {
        idx += 1;
    }
    idx
}

pub fn parse_iter<T: Iterator<Item = Vec<u8>>>(mut it: T) -> usize
where
    T: Send + Sync,
{
    let mut total = 0usize;
    for chunk in &mut it {
        unsafe {
            let p = chunk.as_ptr().add(0);
            total += *p as usize;
        }
    }
    total
}
"""
    fuzzer = PatchRewardsFuzzer()
    ranked = fuzzer.rank_targets(
        source_code=rust_source,
        file_path="src/lib.rs",
        language=SourceLanguage.RUST,
    )
    names = {c.function_name for c in ranked}
    assert names == {"parse_ffi", "decode_header", "parse_iter"}
    iter_cand = next(c for c in ranked if c.function_name == "parse_iter")
    assert any(s.category == "rust_unsafe_block" for s in iter_cand.signals)
    ffi_cand = next(c for c in ranked if c.function_name == "parse_ffi")
    assert any(s.category == "pointer_arithmetic" for s in ffi_cand.signals)


def test_patch_rewards_fuzzer_rust_scoring_and_boundary_validation() -> None:
    rust_source = """
pub fn parse_frame_unchecked(data: &[u8]) -> usize {
    let mut pos = 0usize;
    while pos < data.len() {
        let ptr = data.as_ptr();
        unsafe {
            let slice = core::slice::from_raw_parts(ptr.add(pos), 1);
            pos += slice[0] as usize + 1;
        }
    }
    pos
}
"""
    fuzzer = PatchRewardsFuzzer()
    ranked = fuzzer.rank_targets(
        source_code=rust_source,
        file_path="src/frame.rs",
        language=SourceLanguage.RUST,
    )
    assert len(ranked) == 1
    cats = {s.category for s in ranked[0].signals}
    assert "rust_unsafe_block" in cats
    assert "pointer_arithmetic" in cats

    bundle = fuzzer.generate_harness_bundle(ranked[0])
    assert "fuzz_target!" in bundle.harness_source
    assert "-Zsanitizer=address" in bundle.compile_command

    for bad_cov in (True, float("nan"), float("inf"), -0.1, 100.1):
        with pytest.raises(ValidationError):
            CoverageStat("fn", "a.c", runtime_coverage_pct=bad_cov)  # type: ignore[arg-type]
    with pytest.raises(ValidationError):
        CoverageStat("fn", "a.c", reached_by_fuzzers=-1)
    with pytest.raises(ValidationError):
        CoverageStat("fn", "a.c", reached_by_fuzzers=True)


def test_fuzz_introspector_client_canonical_json_and_disk_cache(tmp_path: Path) -> None:
    canonical_payload = {
        "all-functions": [
            {
                "Function name": "ASN1_item_d2i",
                "Function filename": "crypto/asn1/tasn_dec.c",
                "Cyclomatic complexity": 24,
                "Reached by Fuzzers": ["asn1_fuzzer", "x509_fuzzer"],
                "Runtime code coverage": "42.5%",
            },
            {
                "Function name": "parse_obscure_ext",
                "Function filename": "crypto/x509/v3_ext.c",
                "Cyclomatic complexity": 15,
                "Reached by Fuzzers": [],
                "Runtime code coverage": 0.0,
            },
        ]
    }
    transport_calls = {"count": 0}

    def mock_transport(url: str, headers: dict[str, str], timeout_s: float) -> bytes:
        transport_calls["count"] += 1
        assert "openssl" in url
        return json.dumps(canonical_payload).encode("utf-8")

    client = FuzzIntrospectorClient(
        cache_dir=tmp_path / "fi_cache",
        cache_ttl_seconds=3600,
        transport=mock_transport,
    )
    stats1 = client.fetch_project_coverage("openssl")
    assert transport_calls["count"] == 1
    assert len(stats1) == 2
    assert stats1[0].function_name == "ASN1_item_d2i"
    assert stats1[0].file_path == "crypto/asn1/tasn_dec.c"
    assert stats1[0].cyclomatic_complexity == 24
    assert stats1[0].reached_by_fuzzers == 2
    assert stats1[0].runtime_coverage_pct == 42.5
    assert stats1[1].reached_by_fuzzers == 0

    # Second call hits local disk cache (zero extra HTTP calls)
    stats2 = client.fetch_project_coverage("openssl")
    assert transport_calls["count"] == 1
    assert stats2 == stats1

    # force_refresh bypasses cache
    client.fetch_project_coverage("openssl", force_refresh=True)
    assert transport_calls["count"] == 2

    # CamelCase schema also normalized cleanly
    camel = parse_fuzz_introspector_summary(
        {
            "allFunctions": [
                {
                    "functionName": "decodeFrame",
                    "filePath": "src/decode.cc",
                    "cyclomaticComplexity": 7,
                    "reachedByFuzzers": 1,
                    "runtimeCodeCoverage": 15.0,
                }
            ]
        }
    )
    assert len(camel) == 1 and camel[0].function_name == "decodeFrame"

    # Non-http(s) base URL rejected
    with pytest.raises(ValidationError):
        FuzzIntrospectorClient(base_url="file:///tmp/evil")


# ---------------------------------------------------------------------------
