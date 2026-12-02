"""Zero-to-PR interactive onboarding wizard for external & local Zama users.

Takes a freshly cloned Zama repo from zero configuration to:
1. Verified prerequisites (python3, git, c++/cc, gh auth, lake/lean)
2. Cloned/linked upstream pequalnp repo (PNP_REPO) + Lean build cache check
3. Configured .env (PNP_REPO, PNP_HANDLE, ZAMA_FLEET, ZAMA_AI_PROVIDERS)
4. Compiled native C/C++ solvers (`solvers/*/build`)
5. Verified acceptance-criteria gate (pre-lint: UTF-8, <512 KiB, no sorry/axiom/native_decide,
   exact theorem template match + optional standalone Lean smoke check)
"""
from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Callable

from .config import load_config
from .registry import SolverRegistry
from .upstream import UpstreamBridge, prelint_lean

DEFAULT_UPSTREAM_GIT = "https://github.com/pequalnp/pequalnp.git"


def _detect_gh_handle() -> str:
    if not shutil.which("gh"):
        return ""
    try:
        out = subprocess.check_output(
            ["gh", "api", "user", "-q", ".login"],
            stderr=subprocess.DEVNULL,
            text=True,
            timeout=5,
        ).strip()
        return out
    except Exception:
        return ""


def _gh_is_authed() -> tuple[bool, str]:
    if not shutil.which("gh"):
        return False, "gh CLI not installed (brew install gh / https://cli.github.com)"
    try:
        cp = subprocess.run(
            ["gh", "auth", "status"],
            capture_output=True,
            text=True,
            timeout=6,
        )
        if cp.returncode == 0:
            handle = _detect_gh_handle()
            return True, f"authenticated as {handle}" if handle else "authenticated"
        return False, "not logged in (run `gh auth login`)"
    except Exception as e:
        return False, str(e)


def _find_candidate_pnp_repos(root: Path) -> list[Path]:
    home = Path.home()
    candidates = [
        root.parent / "pequalnp",
        home / "pequalnp",
        home / "pnp-work2",
        home / "pequalnp-proofs",
    ]
    found: list[Path] = []
    for c in candidates:
        if (c / "tools" / "pnp.sh").is_file() and c not in found:
            found.append(c)
    return found


def _acceptance_smoke_check(root: Path) -> tuple[bool, str]:
    """Verify Zama's strict PR acceptance-criteria pre-lint gate end-to-end."""
    sample_template = "theorem test_unit : True := by sorry"
    with tempfile.TemporaryDirectory(prefix="zama_onboard_") as td:
        good = Path(td) / "good.lean"
        good.write_text("theorem test_unit : True := by\n  trivial\n", encoding="utf-8")
        res_good = prelint_lean(good, template=sample_template)
        if not res_good.ok:
            return False, f"valid proof rejected: {res_good.errors}"

        bad_sorry = Path(td) / "bad_sorry.lean"
        bad_sorry.write_text("theorem test_unit : True := by sorry\n", encoding="utf-8")
        if prelint_lean(bad_sorry, template=sample_template).ok:
            return False, "gate failed to block `sorry`"

        bad_axiom = Path(td) / "bad_axiom.lean"
        bad_axiom.write_text("axiom cheat : True\ntheorem test_unit : True := cheat\n", encoding="utf-8")
        if prelint_lean(bad_axiom, template=sample_template).ok:
            return False, "gate failed to block `axiom`"

        bad_tpl = Path(td) / "bad_tpl.lean"
        bad_tpl.write_text("theorem wrong_name : True := by trivial\n", encoding="utf-8")
        if prelint_lean(bad_tpl, template=sample_template).ok:
            return False, "gate failed to block mismatched theorem template"

    return True, "UTF-8, <512 KiB, no sorry/axiom/native_decide, exact template match"


def _write_env_file(
    env_path: Path,
    *,
    pnp_repo: Path,
    handle: str,
    fleet: str = "",
    ai_providers: str = "",
) -> None:
    content = (
        "# Local Zama configuration (gitignored)\n"
        f"PNP_REPO={pnp_repo}\n"
        f"PNP_HANDLE={handle}\n"
        "PNP_MODEL=deterministic\n"
        "ZAMA_LEDGER=ledger.sqlite\n"
        "ZAMA_RUNS_DIR=runs\n"
        f"ZAMA_AI_PROVIDERS={ai_providers}\n"
        f"ZAMA_FLEET={fleet}\n"
    )
    env_path.write_text(content, encoding="utf-8")


def run_onboard(
    root: Path,
    *,
    non_interactive: bool = False,
    pnp_repo_arg: str = "",
    handle_arg: str = "",
    fleet_arg: str = "",
    ai_arg: str = "",
    skip_build: bool = False,
    clone_if_missing: bool = False,
    input_fn: Callable[[str], str] = input,
) -> int:
    """Run the Zama Zero-to-PR onboarding wizard."""
    print("=" * 68)
    print("  ZAMA ONBOARDING WIZARD — Zero to Verified pequalnp.com PRs")
    print("=" * 68)

    # 1. Prerequisites check
    gh_ok, gh_msg = _gh_is_authed()
    checks = [
        ("python3", True, sys.version.split()[0]),
        ("git", shutil.which("git") is not None, shutil.which("git") or "missing"),
        ("c++/cc", bool(shutil.which("c++") or shutil.which("cc")), shutil.which("c++") or shutil.which("cc") or "missing"),
        ("lake/lean", shutil.which("lake") is not None, shutil.which("lake") or "missing (installed by tools/pnp.sh setup)"),
        ("gh auth", gh_ok, gh_msg),
    ]
    print("\n[1/5] Checking prerequisites:")
    for name, ok, detail in checks:
        print(f"  [{'OK  ' if ok else 'WARN'}] {name:10s} {detail}")

    # 2. Resolve PNP_REPO
    print("\n[2/5] Upstream pequalnp repository (PNP_REPO):")
    candidates = _find_candidate_pnp_repos(root)
    default_repo = (
        Path(pnp_repo_arg).expanduser()
        if pnp_repo_arg
        else (candidates[0] if candidates else root.parent / "pequalnp")
    )

    if non_interactive:
        repo_path = default_repo.resolve()
    else:
        if candidates:
            print(f"  Detected local repo: {candidates[0]}")
        ans = input_fn(f"  Path to pequalnp repo [{default_repo}]: ").strip()
        repo_path = Path(ans).expanduser().resolve() if ans else default_repo.resolve()

    if not (repo_path / "tools" / "pnp.sh").is_file():
        should_clone = clone_if_missing
        if not non_interactive and not should_clone:
            c_ans = input_fn(f"  tools/pnp.sh not found at {repo_path}. Clone {DEFAULT_UPSTREAM_GIT} there? [y/N]: ").strip().lower()
            should_clone = c_ans in ("y", "yes", "s", "si")
        if should_clone and shutil.which("git"):
            print(f"  Cloning {DEFAULT_UPSTREAM_GIT} -> {repo_path} ...")
            cp = subprocess.run(["git", "clone", DEFAULT_UPSTREAM_GIT, str(repo_path)])
            if cp.returncode != 0:
                print(f"  [FAIL] git clone failed (rc={cp.returncode})")
                return 1
            if (repo_path / "tools" / "pnp.sh").is_file() and not (repo_path / ".lake").exists():
                print("  Running tools/pnp.sh setup (Lean toolchain + cache)...")
                subprocess.run([str(repo_path / "tools" / "pnp.sh"), "setup"], cwd=str(repo_path))
        else:
            print(f"  [WARN] {repo_path}/tools/pnp.sh not found yet. Set PNP_REPO later or clone upstream.")

    # 3. Handle, Fleet & AI Providers
    print("\n[3/5] Identity, Fleet & AI:")
    detected_handle = handle_arg or _detect_gh_handle() or os.environ.get("USER", "researcher")
    if non_interactive:
        handle = detected_handle
        fleet = fleet_arg
        ai_providers = ai_arg
    else:
        h_in = input_fn(f"  GitHub handle (PNP_HANDLE) [{detected_handle}]: ").strip()
        handle = h_in or detected_handle
        fleet = input_fn("  Optional SSH fleet (e.g. air=user@host:4, blank=single machine) []: ").strip()
        ai_providers = input_fn("  Optional AI providers for zero-day distill (e.g. claude,codex, blank=off) []: ").strip()

    env_path = root / ".env"
    _write_env_file(env_path, pnp_repo=repo_path, handle=handle, fleet=fleet, ai_providers=ai_providers)
    print(f"  [OK  ] Wrote {env_path}")

    # 4. Build native C/C++ solvers
    print("\n[4/5] Compiling native deterministic solvers:")
    registry = SolverRegistry(root / "solvers")
    if skip_build:
        print(f"  [SKIP] {len(registry.solvers)} solvers discovered (--skip-build)")
    else:
        ok_cnt = 0
        for name, ok, msg in registry.build_all():
            if ok:
                ok_cnt += 1
            print(f"  [{'OK  ' if ok else 'WARN'}] {name:12s} {msg}")
        print(f"  Built/verified {ok_cnt}/{len(registry.solvers)} solvers.")

    # 5. Acceptance criteria & doctor verification
    print("\n[5/5] Verifying PR acceptance criteria & upstream bridge:")
    gate_ok, gate_msg = _acceptance_smoke_check(root)
    print(f"  [{'OK  ' if gate_ok else 'FAIL'}] acceptance  {gate_msg}")

    cfg = load_config(root)
    bridge = UpstreamBridge(cfg.pnp_repo, handle=cfg.pnp_handle, model=cfg.pnp_model)
    up_ok, up_msg = bridge.is_ready()
    print(f"  [{'OK  ' if up_ok else 'WARN'}] upstream    {up_msg}")

    print("\n" + "=" * 68)
    if gate_ok and up_ok:
        print("  READY! Run `./zama` for autonomous TUI (verify-only),")
        print("  or `./zama ship --submit` to open verified PRs automatically.")
    else:
        print("  ALMOST READY: finish cloning PNP_REPO and run `./zama doctor`.")
    print("=" * 68)
    return 0 if gate_ok else 1
