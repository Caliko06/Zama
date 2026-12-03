"""Auto-distiller: detects unknown theorem families on the board,
fetches a merged public reference proof from open-goat/pequalnp-proofs,
and uses configured model-agnostic AI providers to synthesize & Lean-verify
a reusable deterministic solver plugin under solvers/<name>/.
"""
from __future__ import annotations

import json
import re
import shutil
import subprocess
import tempfile
import time
from collections import defaultdict
from pathlib import Path
from typing import Any

from .agents import _call_cli, _call_ollama, _call_openai_compat
from .config import Config
from .ledger import Ledger, Receipt, sha256_file, sha256_text
from .race import DEFAULT_UPSTREAM_GH, EventLog, fetch_board, fetch_unit_detail
from .registry import SolverRegistry, SolverSpec, row_statement_text, row_unit_id
from .upstream import UpstreamBridge, prelint_lean


def family_signature(row: dict[str, Any]) -> str:
    """Normalize a unit title/statement into a stable family signature (Shipping newfam.py parity)."""
    title = str(row.get("title") or "").strip()
    if not title:
        title = row_statement_text(row).splitlines()[0] if row_statement_text(row) else "unknown"
    sig = re.sub(r"\b0x[0-9a-fA-F]+\b", "<HEX>", title)
    # Collapse variable-length edge/number lists like "0-3 0-4 1-4 ..." or "1, 2, 3, 4"
    sig = re.sub(r"(?:\b\d+-\d+\b(?:\s+|,\s*)){2,}\b\d+-\d+\b", "<LIST>", sig)
    sig = re.sub(r"(?:\b\d+\b(?:,\s*|\s+)){3,}\b\d+\b", "<LIST>", sig)
    sig = re.sub(r"\d+", "<N>", sig)
    return sig[:160]


def slug_from_signature(sig: str) -> str:
    cleaned = sig.replace("<N>", " ")
    words = re.findall(r"[a-zA-Z]+", cleaned.lower())
    base = "_".join(words[:4]) or "auto"
    h = sha256_text(sig)[:6]
    return f"auto_{base[:24]}_{h}"


def find_unknown_families(
    registry: SolverRegistry,
    board: list[dict[str, Any]],
    min_open: int = 2,
) -> list[tuple[str, list[dict[str, Any]]]]:
    """Group unmatched board units by normalized signature, sorted by open count desc."""
    groups: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for row in board:
        if registry.match(row):
            continue
        groups[family_signature(row)].append(row)
    ranked = [(sig, rows) for sig, rows in groups.items() if len(rows) >= min_open]
    ranked.sort(key=lambda x: len(x[1]), reverse=True)
    return ranked


def fetch_reference_proof(sig: str, upstream_repo: str = DEFAULT_UPSTREAM_GH) -> str:
    """Best-effort fetch of a recently merged public Lean proof with a similar title."""
    keywords = [w for w in re.findall(r"[a-zA-Z]{4,}", sig) if w.lower() not in ("that", "with", "most", "least", "from")][:4]
    if not keywords:
        return ""
    query = " ".join(keywords)
    try:
        proc = subprocess.run(
            ["gh", "pr", "list", "-R", upstream_repo, "--state", "merged", "--search", query, "--limit", "3", "--json", "number"],
            capture_output=True,
            text=True,
            timeout=20,
        )
        if proc.returncode != 0:
            return ""
        prs = json.loads(proc.stdout)
        for pr in prs:
            num = pr.get("number")
            diff = subprocess.run(
                ["gh", "pr", "diff", str(num), "-R", upstream_repo],
                capture_output=True,
                text=True,
                timeout=20,
            )
            if diff.returncode == 0 and diff.stdout:
                added = [l[1:] for l in diff.stdout.splitlines() if l.startswith("+") and not l.startswith("+++")]
                if len(added) >= 5:
                    return "\n".join(added[:350])
    except Exception:
        return ""
    return ""


def _build_distill_prompt(sig: str, sample_row: dict[str, Any], ref_proof: str) -> str:
    ref_block = f"\nPublic merged reference proof for a similar theorem:\n```lean\n{ref_proof[:8000]}\n```\n" if ref_proof else ""
    return (
        "You are an expert formal-verification engineer building a deterministic solver plugin for Zama (pequalnp.com).\n"
        f"Target family signature: {sig}\n"
        "Return TWO fenced code blocks:\n"
        "1. A ```json block for `solver.json` with keys: name, family, description, match_regex, build ([]), command ([\"python3\", \"solve.py\", \"{row}\", \"{out_dir}\"]), timeout_s.\n"
        "2. A ```python block for `solve.py` (Python 3 stdlib only) that:\n"
        "   - Takes `<row.json> <out_dir>` on sys.argv\n"
        "   - Emits a complete, valid Lean 4 file (< 512 KiB, no sorry, no native_decide, only allowed limit `set_option ... in`)\n"
        "   - Prints `OK <lean_path>` on stdout on success, or exits non-zero on stderr.\n"
        f"{ref_block}\n"
        "Sample row JSON:\n"
        f"```json\n{json.dumps(sample_row, indent=2)[:4000]}\n```\n"
    )


def _extract_code_block(text: str, lang: str) -> str:
    m = re.search(rf"```{lang}\s*\n(.*?)```", text, re.DOTALL | re.IGNORECASE)
    return m.group(1).strip() if m else ""


def _call_any_provider(cfg: Config, prompt: str, timeout_s: int = 240) -> tuple[bool, str, str, str]:
    """Returns (ok, provider, raw_text, error)."""
    if not cfg.ai_providers:
        return False, "none", "", "no ZAMA_AI_PROVIDERS configured"
    last_err = "no provider succeeded"
    for prov in cfg.ai_providers:
        if prov == "ollama":
            r = _call_ollama(cfg, prompt, timeout_s)
        elif prov == "openai":
            r = _call_openai_compat(cfg, prompt, timeout_s)
        elif prov == "claude":
            r = _call_cli("claude", ["claude", "-p", "--output-format", "text"], prompt, timeout_s)
        elif prov == "codex":
            r = _call_cli("codex", ["codex", "exec", "-"], prompt, timeout_s)
        else:
            continue
        if r.ok and r.raw_text:
            return True, prov, r.raw_text, ""
        last_err = f"{prov}: {r.error}"
    return False, ",".join(cfg.ai_providers), "", last_err


def distill_family(
    cfg: Config,
    sig: str,
    sample_row: dict[str, Any],
    bridge: UpstreamBridge,
    ledger: Ledger,
    events: EventLog,
    *,
    ref_lean_path: Path | None = None,
    standalone_lean: bool = True,
) -> tuple[bool, str]:
    """Synthesize, Lean-verify, and (only if verified) promote a new solver plugin."""
    unit_id = row_unit_id(sample_row)
    if "statement" not in sample_row and "gaps" not in sample_row:
        hydrated = fetch_unit_detail(unit_id)
        if hydrated:
            sample_row = hydrated

    stmt = row_statement_text(sample_row)
    stmt_hash = sha256_text(stmt)
    slug = slug_from_signature(sig)
    t0 = time.monotonic()

    events.emit(worker="dst", unit_id=unit_id, solver=slug, phase="distill", status="running", detail=sig[:80])
    ref_proof = ref_lean_path.read_text(encoding="utf-8") if (ref_lean_path and ref_lean_path.is_file()) else fetch_reference_proof(sig)
    prompt = _build_distill_prompt(sig, sample_row, ref_proof)

    ok, prov, raw, err = _call_any_provider(cfg, prompt)
    if not ok:
        rec = Receipt(unit_id, slug, stmt_hash, slug, prov, "hypothesis_failed", None, time.monotonic() - t0, failure_reason=err)
        ledger.record(rec)
        events.emit(worker="dst", unit_id=unit_id, solver=slug, phase="distill", status="hypothesis_failed", elapsed_s=rec.elapsed_s, detail=err)
        return False, err

    manifest_raw = _extract_code_block(raw, "json")
    py_code = _extract_code_block(raw, "python")
    if not py_code:
        err = "provider response missing ```python block for solve.py"
        ledger.record(Receipt(unit_id, slug, stmt_hash, slug, prov, "hypothesis_failed", None, time.monotonic() - t0, failure_reason=err))
        return False, err

    try:
        manifest = json.loads(manifest_raw) if manifest_raw else {}
    except json.JSONDecodeError:
        manifest = {}

    manifest.setdefault("name", slug)
    manifest.setdefault("family", slug)
    manifest.setdefault("description", f"Auto-distilled solver for: {sig[:80]}")
    manifest.setdefault("match_regex", re.escape(sig).replace(r"\<N\>", r"\d+"))
    manifest["build"] = []
    manifest["command"] = ["python3", "solve.py", "{row}", "{out_dir}"]
    manifest.setdefault("timeout_s", 60)

    # Stage, run on sample_row, pre-lint, and verify in Lean 4 before promoting
    with tempfile.TemporaryDirectory(prefix="zama_distill_") as td:
        stage_dir = Path(td) / slug
        stage_dir.mkdir(parents=True, exist_ok=True)
        (stage_dir / "solver.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
        (stage_dir / "solve.py").write_text(py_code + "\n", encoding="utf-8")
        row_file = Path(td) / f"{unit_id}.row.json"
        row_file.write_text(json.dumps(sample_row, indent=2), encoding="utf-8")
        out_dir = Path(td) / "out"

        spec = SolverSpec(
            name=manifest["name"],
            family=manifest["family"],
            description=manifest["description"],
            match_regex=manifest["match_regex"],
            command=tuple(manifest["command"]),
            build=(),
            timeout_s=int(manifest["timeout_s"]),
            directory=stage_dir,
        )
        reg = SolverRegistry(Path(td))
        sres = reg.run(spec, row_file, out_dir)
        if not sres.ok or sres.lean_path is None:
            err = f"distilled solver failed: {sres.reason}"
            ledger.record(Receipt(unit_id, slug, stmt_hash, slug, prov, "hypothesis_failed", None, time.monotonic() - t0, failure_reason=err))
            events.emit(worker="dst", unit_id=unit_id, solver=slug, phase="distill", status="solver_fail", elapsed_s=time.monotonic() - t0, detail=err)
            return False, err

        lint = prelint_lean(sres.lean_path)
        proof_hash = sha256_file(sres.lean_path)
        if not lint.ok:
            err = "lint_fail: " + "; ".join(lint.errors[:3])
            ledger.record(Receipt(unit_id, slug, stmt_hash, slug, prov, "lint_fail", 1, time.monotonic() - t0, proof_hash, err))
            return False, err

        chk = bridge.check_standalone_lean(sres.lean_path) if standalone_lean else bridge.check(unit_id, sres.lean_path)
        if chk.rc != 0:
            err = (chk.stderr.strip() or chk.stdout.strip() or f"rc={chk.rc}")[:400]
            ledger.record(Receipt(unit_id, slug, stmt_hash, slug, prov, "lean_fail", chk.rc, time.monotonic() - t0, proof_hash, err))
            events.emit(worker="dst", unit_id=unit_id, solver=slug, phase="distill", status="lean_fail", elapsed_s=time.monotonic() - t0, detail=err)
            return False, err

        # Promoted! Verified by Lean 4.
        target_dir = cfg.root / "solvers" / manifest["name"]
        if target_dir.exists():
            shutil.rmtree(target_dir)
        shutil.copytree(stage_dir, target_dir)
        elapsed = time.monotonic() - t0
        ledger.record(Receipt(unit_id, manifest["family"], stmt_hash, manifest["name"], prov, "verified", 0, elapsed, proof_hash, metadata={"distilled": True}))
        events.emit(worker="dst", unit_id=unit_id, solver=manifest["name"], phase="distill", status="verified", elapsed_s=elapsed, detail="promoted to solvers/")
        return True, f"promoted verified solver -> {target_dir}"


def run_distill_scan(
    cfg: Config,
    *,
    board_source: str | None = None,
    min_open: int = 2,
    max_families: int = 1,
    once: bool = True,
    poll_s: int = 120,
    ref_lean: str | None = None,
) -> int:
    bridge = UpstreamBridge(cfg.pnp_repo, handle=cfg.pnp_handle, model=cfg.pnp_model)
    events = EventLog(cfg.runs_dir / "events.jsonl")
    ledger = Ledger(cfg.ledger_path)
    try:
        while True:
            reg = SolverRegistry(cfg.root / "solvers", auto_waves_path=cfg.runs_dir / "auto_waves.json")
            board = fetch_board(board_source)
            unknowns = find_unknown_families(reg, board, min_open=min_open)
            print(f"[distill] board={len(board)} unknown_families={len(unknowns)} providers={','.join(cfg.ai_providers) or 'none'}")
            for sig, rows in unknowns[:max_families]:
                print(f"  candidate ({len(rows)} open): {sig[:90]}")
                if not cfg.ai_providers:
                    continue
                ok, msg = distill_family(
                    cfg, sig, rows[0], bridge, ledger, events,
                    ref_lean_path=Path(ref_lean) if ref_lean else None,
                )
                print(f"  -> {'OK' if ok else 'SKIP'}: {msg}")
            if once:
                return 0
            time.sleep(poll_s)
    finally:
        ledger.close()
