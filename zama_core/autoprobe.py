"""Zero-day wave autoprobe: detects uncovered board waves, probes existing solvers
in isolated directories, verifies exact statement/import/Lean compatibility, and
hot-registers winning wave patterns into `runs/auto_waves.json` for `SolverRegistry`.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Any

from .config import Config
from .distill import find_unknown_families
from .ledger import Ledger
from .race import EventLog, fetch_board, fetch_unit_detail
from .registry import SolverRegistry, SolverSpec, row_statement_text, row_unit_id
from .status import notify_new_wave
from .upstream import UpstreamBridge, prelint_lean


def wave_hash(sig: str) -> str:
    return hashlib.sha1(sig.encode("utf-8")).hexdigest()[:10]


def title_to_regex(sample_title: str) -> str:
    parts = re.split(r"(\d+)", sample_title.strip())
    rx = "^" + "".join(r"\d+" if p.isdigit() else re.escape(p) for p in parts)
    return rx[:260]


def is_value_row(row: dict[str, Any]) -> bool:
    """Return True if `row` represents a value-kind unit (even when live /desk/row omits `kind`)."""
    inner = row["gaps"][0] if isinstance(row.get("gaps"), list) and row["gaps"] else (row.get("gap") if isinstance(row.get("gap"), dict) else row)
    if not isinstance(inner, dict):
        return False
    kind = str(inner.get("kind") or row.get("kind") or "").lower()
    if kind == "value":
        return True
    if any("@@VALUE@@" in str(inner.get(k) or "") for k in ("template", "statement", "file_form", "module")):
        return True
    if bool(inner.get("value_holes")):
        return True
    if "value_max" in inner and inner.get("value_max") is not None:
        return True
    return False


def check_imports_ok(lean_path: Path, row: dict[str, Any]) -> tuple[bool, str]:
    """Ensure every `import` in `lean_path` is `Mathlib*` or explicitly listed in `row['imports']`."""
    inner = row["gaps"][0] if isinstance(row.get("gaps"), list) and row["gaps"] else (row.get("gap") if isinstance(row.get("gap"), dict) else row)
    raw_imports = inner.get("imports") if isinstance(inner, dict) else None
    if isinstance(raw_imports, list) and any(str(x).strip() for x in raw_imports):
        allowed = {str(x).strip() for x in raw_imports if str(x).strip()}
    else:
        blob = "\n".join(str(inner.get(k) or "") for k in ("template", "statement", "prompt")) if isinstance(inner, dict) else ""
        allowed = {"PEqualNP.Defs"} | set(re.findall(r"PEqualNP(?:\.[A-Za-z0-9_]+)+", blob))
    for lineno, line in enumerate(lean_path.read_text(encoding="utf-8").splitlines(), 1):
        m = re.match(r"^\s*import\s+(\S+)", line)
        if m:
            mod = m.group(1)
            if mod == "Mathlib" or mod.startswith("Mathlib."):
                continue
            if mod not in allowed:
                return False, f"L{lineno}: disallowed import {mod}"
    return True, "ok"


def check_statement_match(lean_path: Path, row: dict[str, Any], k: int = 0) -> tuple[bool, str]:
    """Verify the generated .lean proves the row's exact predicates and arity parameters (<10 ms)."""
    inner = row["gaps"][0] if isinstance(row.get("gaps"), list) and row["gaps"] else row
    kind = str(inner.get("kind") or row.get("kind") or "").lower()
    if lean_path.name.startswith("V_") and not is_value_row(row):
        return False, f"value proof on non-value unit (kind={kind or 'prove'})"
    stmt = str(inner.get("statement") or inner.get("template") or "").strip()
    if not stmt:
        return False, "no_statement_field"

    expected = stmt.replace("@@VALUE@@", str(k))

    def _norm(s: str) -> str:
        s = re.sub(r"\(i\s*:\s*Fin\s+6\)\s*\(j\s*:\s*Fin\s+6\)", "(i j : Fin 6)", s)
        return re.sub(r"\s+", " ", s).strip()

    lean_norm = _norm(lean_path.read_text(encoding="utf-8"))
    exp_norm = _norm(expected)
    thm_tail = lean_norm.split("theorem PEqualNP.Outside.")[-1]

    for pred in ("Monotone2", "FanInTwo", "ReadsBack", "notCount", "Represents", "HasCircuitSize"):
        in_exp = pred in exp_norm
        in_lean = pred in thm_tail
        if in_exp != in_lean:
            return False, f"statement predicate mismatch: {pred} (expected={in_exp}, got={in_lean})"

    for pat, label in (
        (r"ReadsBack\s+\d+", "ReadsBack N"),
        (r"Fin\s+\d+", "Fin N"),
        (r"HasCircuitSize\s+\d+", "HasCircuitSize N"),
        (r"notCount\s+C\s*≤\s*\d+", "notCount bound"),
    ):
        exp_m = set(re.findall(pat, exp_norm))
        lean_m = set(re.findall(pat, thm_tail))
        if exp_m != lean_m:
            return False, f"statement param mismatch ({label}): expected={sorted(exp_m)}, got={sorted(lean_m)}"

    return True, "ok"


def _load_auto_waves(path: Path) -> list[dict[str, Any]]:
    if not path.is_file():
        return []
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        return data if isinstance(data, list) else []
    except Exception:
        return []


def _save_auto_waves(path: Path, entries: list[dict[str, Any]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(entries, indent=2) + "\n", encoding="utf-8")
    os.replace(tmp, path)


def _rank_candidate_solvers(specs: list[SolverSpec], row: dict[str, Any], limit: int = 4) -> list[SolverSpec]:
    hay = (row_statement_text(row) + " " + str(row.get("title") or "")).lower()
    scored: list[tuple[int, SolverSpec]] = []
    for s in specs:
        tokens = set(re.findall(r"[a-z0-9]{3,}", f"{s.name} {s.family} {s.description}".lower()))
        hits = sum(1 for tok in tokens if tok in hay)
        if hits > 0:
            scored.append((hits, s))
    scored.sort(key=lambda x: x[0], reverse=True)
    return [s for _, s in scored[:limit]] or specs[:limit]


def probe_wave(
    cfg: Config,
    registry: SolverRegistry,
    bridge: UpstreamBridge,
    sig: str,
    rows: list[dict[str, Any]],
    *,
    events: EventLog | None = None,
    verify_lean: bool = True,
) -> tuple[bool, str]:
    """Probe candidate solvers on the easiest sample row of an uncovered wave."""
    # Pick easiest sample (lowest value_max if present)
    sample = min(rows, key=lambda r: int(r.get("value_max") or r.get("vmax") or 999))
    unit_id = row_unit_id(sample)
    if "statement" not in sample and "template" not in sample and "gaps" not in sample:
        hydrated = fetch_unit_detail(unit_id)
        if hydrated:
            sample = hydrated

    wh = wave_hash(sig)
    candidates = _rank_candidate_solvers(registry.solvers, sample)
    if not candidates:
        return False, "no candidate solvers"

    with tempfile.TemporaryDirectory(prefix=f"zama_probe_{wh}_") as td:
        tdp = Path(td)
        row_file = tdp / f"{unit_id}.row.json"
        row_file.write_text(json.dumps(sample, indent=2), encoding="utf-8")

        # Run candidate solvers in parallel, each in its own isolated output dir
        results = []
        with ThreadPoolExecutor(max_workers=min(len(candidates), 4)) as pool:
            futs = {
                pool.submit(registry.run, spec, row_file, tdp / spec.name): spec
                for spec in candidates
            }
            for fut in as_completed(futs):
                spec = futs[fut]
                try:
                    res = fut.result()
                except Exception as exc:
                    continue
                if res.ok and res.lean_path is not None:
                    results.append((spec, res))

        for spec, sres in results:
            assert sres.lean_path is not None
            k_m = re.search(r"\bk=(\d+)", sres.stdout)
            k_val = int(k_m.group(1)) if k_m else 0

            ok_st, st_msg = check_statement_match(sres.lean_path, sample, k=k_val)
            if not ok_st:
                continue

            lint = prelint_lean(sres.lean_path)
            if not lint.ok:
                continue

            ok_imp, _imp_msg = check_imports_ok(sres.lean_path, sample)
            if not ok_imp:
                continue

            if verify_lean:
                chk = bridge.check_standalone_lean(sres.lean_path)
                if chk.rc != 0:
                    continue

            # Verified winner: hot-register wave pattern into runs/auto_waves.json
            auto_path = cfg.runs_dir / "auto_waves.json"
            entries = _load_auto_waves(auto_path)
            sample_title = str(sample.get("title") or sig)
            rx = title_to_regex(sample_title)
            if not any(e.get("wave_hash") == wh for e in entries):
                entries.append(
                    {
                        "wave_hash": wh,
                        "signature": sig,
                        "match_regex": rx,
                        "solver": spec.name,
                        "verified_unit": unit_id,
                        "registered_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                    }
                )
                _save_auto_waves(auto_path, entries)

            if events is not None:
                events.emit(
                    worker="prb",
                    unit_id=unit_id,
                    solver=spec.name,
                    phase="autoprobe",
                    status="registered",
                    elapsed_s=sres.elapsed_s,
                    detail=f"wave={wh} ({len(rows)} open)",
                )
            return True, f"registered wave {wh} -> solver={spec.name} (verified on {unit_id})"

    return False, f"no existing solver cracked wave {wh} ({len(rows)} open)"




def _solvers_max_mtime(solvers_dir: Path) -> float:
    mt = 0.0
    if not solvers_dir.is_dir():
        return mt
    for p in solvers_dir.rglob("*"):
        if p.is_file() and p.suffix in {".py", ".c", ".cpp", ".json"}:
            try:
                mt = max(mt, p.stat().st_mtime)
            except OSError:
                pass
    return mt


def record_zeroday_wave(cfg: Config, whash: str, rows: list[dict[str, Any]], reason: str) -> Path | None:
    """Append high-volume uncovered waves to runs/zeroday_queue.jsonl and trigger optional ZAMA_ZERODAY_HOOK."""
    if len(rows) < 5:
        return None
    qpath = cfg.runs_dir / "zeroday_queue.jsonl"
    qpath.parent.mkdir(parents=True, exist_ok=True)
    sample = rows[0]
    rec = {
        "ts": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "wave_hash": whash,
        "count": len(rows),
        "sample_id": row_unit_id(sample),
        "title": str(sample.get("title") or "")[:200],
        "reason": reason,
    }
    with qpath.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(rec) + "\n")
    hook = os.environ.get("ZAMA_ZERODAY_HOOK", "").strip()
    if hook:
        try:
            subprocess.Popen(f"{hook} {qpath}", shell=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        except Exception:
            pass
    return qpath


def run_autoprobe(
    cfg: Config,
    *,
    board_source: str | None = None,
    min_open: int = 2,
    once: bool = True,
    poll_s: int = 30,
) -> int:
    bridge = UpstreamBridge(cfg.pnp_repo, handle=cfg.pnp_handle, model=cfg.pnp_model)
    events = EventLog(cfg.runs_dir / "events.jsonl")
    ledger = Ledger(cfg.ledger_path)
    last_solvers_mt = _solvers_max_mtime(cfg.root / "solvers")
    # Hydrate already-probed waves from SQLite so restarts never waste time re-probing unchanged waves
    seen: set[str] = {
        str(w["wave_hash"])
        for w in ledger.list_waves()
        if w.get("state") == "COVERED" or float(w.get("solver_mtime") or 0.0) >= last_solvers_mt
    }
    first_scan = True

    try:
        while True:
            cur_mt = _solvers_max_mtime(cfg.root / "solvers")
            if cur_mt > last_solvers_mt:
                if seen:
                    print(f"[autoprobe] solver files updated -> evicting {len(seen)} cached wave(s) for re-probe", flush=True)
                    seen.clear()
                last_solvers_mt = cur_mt
            reg = SolverRegistry(cfg.root / "solvers", auto_waves_path=cfg.runs_dir / "auto_waves.json")
            try:
                board = fetch_board(
                    board_source,
                    cache_path=cfg.runs_dir / "board_cache.json",
                    cache_ttl_s=45.0,
                )
            except Exception as e:
                backoff = min(120, max(poll_s * 2, 30))
                print(f"[autoprobe] board fetch error ({e}) — backing off {backoff}s", flush=True)
                if once:
                    return 0
                time.sleep(backoff)
                continue
            unknowns = find_unknown_families(reg, board, min_open=min_open)
            print(f"[autoprobe] board={len(board)} uncovered_waves={len(unknowns)}", flush=True)
            for sig, rows in unknowns:
                wh = wave_hash(sig)
                if wh in seen:
                    continue
                seen.add(wh)
                ok, msg = probe_wave(cfg, reg, bridge, sig, rows, events=events, verify_lean=bridge.is_ready()[0])
                sample = rows[0] if rows else {}
                # Only fire desktop notifications for genuinely NEW waves appearing after initial baseline scan
                # and with >= 5 open units (suppress historical backlog & tiny stragglers)
                should_notify = (not first_scan) and len(rows) >= 5
                if ok:
                    m_sol = re.search(r"solver=(\S+)", msg)
                    sol_name = m_sol.group(1) if m_sol else ""
                    ledger.upsert_wave(
                        wh,
                        state="COVERED",
                        signature=sig,
                        match_regex=title_to_regex(str(sample.get("title") or sig)),
                        solver=sol_name,
                        open_count=len(rows),
                        sample_id=row_unit_id(sample),
                        title=str(sample.get("title") or ""),
                        reason=msg,
                        solver_mtime=cur_mt,
                    )
                    if should_notify:
                        notify_new_wave(
                            cfg,
                            whash=wh,
                            kind="COVERED",
                            count=len(rows),
                            sample_title=str(sample.get("title") or sig),
                            solver=sol_name,
                        )
                else:
                    record_zeroday_wave(cfg, wh, rows, msg)
                    ledger.upsert_wave(
                        wh,
                        state="ZERODAY",
                        signature=sig,
                        open_count=len(rows),
                        sample_id=row_unit_id(sample),
                        title=str(sample.get("title") or ""),
                        reason=msg,
                        solver_mtime=cur_mt,
                    )
                    if should_notify:
                        notify_new_wave(
                            cfg,
                            whash=wh,
                            kind="ZERODAY",
                            count=len(rows),
                            sample_title=str(sample.get("title") or sig),
                        )
                print(f"  [{'OK  ' if ok else 'MISS'}] {msg}", flush=True)
            first_scan = False
            if once:
                return 0
            time.sleep(poll_s)
    finally:
        ledger.close()
