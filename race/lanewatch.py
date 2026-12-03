#!/usr/bin/env python3
"""lanewatch.py: one pass, run by launchd local.pnp-lanewatch every 120 s. Writes two lines Shipping shows under the header.

  alert.txt    empty when fine; else why the L-lib lane is not sending (llmprove down, or L-lib units on the board with no PR
               and no FAST_PR from us in 15 min). A new alert also raises a macOS notification once.
  rivals.txt   rank of the last hour from rivals.py (rerun when rivals_state.json is older than 30 min).
"""
import datetime, json, os, re, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
P = lambda f: os.path.join(HERE, f)

def notify(title, body):
    subprocess.run(["osascript", "-e", f'display notification "{body[:180]}" with title "{title[:80]}" sound name "Basso"'], capture_output=True)

def alert():
    if subprocess.run(["pgrep", "-f", "Python -I llmprove.py"], capture_output=True).returncode:
        return "llmprove is not running (launchd local.pnp-llmprove should restart it)"
    try: b = json.loads(subprocess.run(["curl", "-s", "-m", "20", "https://pequalnp.com/desk/board"], capture_output=True, text=True).stdout)
    except ValueError: return ""   # desk unreachable: not the lane's fault, say nothing
    now = datetime.datetime.now(datetime.timezone.utc)
    fresh = [g for g in b.get("gaps", []) if g["id"].startswith("L-lib-") and g.get("kind") == "prove"
             and g.get("reason") not in ("pr_open", "paused_dead")
             and g.get("posted_at") and (now - datetime.datetime.fromisoformat(g["posted_at"].replace("Z", "+00:00"))).total_seconds() < 1800]
    if not fresh: return ""
    cut = time.strftime("%T", time.localtime(time.time() - 900))
    sent = sum(1 for l in open(P("llmprove.log"), errors="replace").readlines()[-3000:] if " FAST_PR " in l and l[:8] >= cut)
    if not sent: return f"{len(fresh)} L-lib units posted in the last 30 min have no PR and llmprove sent 0 PRs in 15 min"
    rate = sum(1 for l in open(P("llmprove.log"), errors="replace").readlines()[-3000:] if "PROPWATCH_RATE" in l and l[:8] >= cut)
    return f"desk per-minute budget eaten {rate}x in 15 min: early leases are blocked (find the daemon polling the desk too often)" if rate >= 5 else ""

def rivals():
    st = P("rivals_state.json")
    if not os.path.exists(st) or time.time() - os.path.getmtime(st) > 1800:
        subprocess.run([sys.executable, "-I", P("rivals.py"), "1"], capture_output=True, timeout=300)
    d = json.load(open(st)); h = sorted(d["handles"].items(), key=lambda kv: -kv[1]["units"])
    us = next((i + 1 for i, (k, _) in enumerate(h) if k == "Caliko06"), None)
    top = "  ".join(f"{k} {v['units']}" for k, v in h[:4])
    mine = f"us #{us} of {len(h)} with {d['handles']['Caliko06']['units']}" if us else f"us 0 of {len(h)}"
    return f"{d['generated_at'][11:16]}Z merged/1h: {top}  ·  {mine}"

def dead_families():
    """A family that only GEN_FAILs is burning CPU on a generator verified on too few units (optimal6, 2026-12-03: 0/109)."""
    import collections; ok, bad = collections.Counter(), collections.Counter()
    for l in open(P("famfeed.log"), errors="replace").readlines()[-4000:]:
        w = l.split()
        if len(w) > 3 and w[3] in ("INBOX", "GEN_FAIL"): (ok if w[3] == "INBOX" else bad)[w[1]] += 1
    dead = [f for f, n in bad.items() if n >= 20 and not ok[f]]
    return f"family generating nothing: {', '.join(f'{f} 0/{bad[f]}' for f in dead)}" if dead else ""

a = " | ".join(x for x in (alert(), dead_families()) if x); old = open(P("alert.txt")).read().strip() if os.path.exists(P("alert.txt")) else ""
open(P("alert.txt"), "w").write(a + "\n" if a else "")
if a and not old: notify("L-lib lane stalled", a)
try: open(P("rivals.txt"), "w").write(rivals() + "\n")
except Exception as e: open(P("rivals.txt"), "w").write(f"rivals.py failed: {e!r}"[:200] + "\n")
