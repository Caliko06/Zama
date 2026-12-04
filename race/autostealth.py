#!/usr/bin/env python3
"""autostealth.py: sustainable batch drain -> automatic stealth mode.

Runs (via mini/extras.sh) while pipeline/SLEEPING does NOT exist.
Lets the current batch run sustainably until exhausted:
  - At least GRACE_S (default 480s = 8m) since wake/startup,
  - 0 uningested .json files in ~/pnp-work2/.pnp/race/inbox,
  - 0 active generator subprocesses under famfeed.py,
  - No PR opened by us (`FAST_PR` in llmprove.log or `SUBMITTED` in ahead.log / ours.txt update)
    for IDLE_PR_S (default 360s = 6m).
Once all hold for 2 consecutive checks (60s), executes `pipeline/stealth on` so Mini + Air drop
to 0% CPU/API load and `wake.py` watches silently until a worthwhile wave (>=8 units) arrives.
Disable anytime via `touch pipeline/NO_AUTOSTEALTH`.
"""
import datetime, os, re, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
RACE = os.path.expanduser("~/pnp-work2/.pnp/race")
INBOX = os.path.join(RACE, "inbox")
SLEEPING = os.path.join(HERE, "SLEEPING")
DISABLE = os.path.join(HERE, "NO_AUTOSTEALTH")
STEALTH_SH = os.path.join(HERE, "stealth")
BRIDGE = os.path.expanduser("~/.claude/skills/sesiones/scripts/bridge.py")
SONNET_NAME = os.environ.get("PNP_SONNET_SESSION", "Sonnet · pequalnp-waves")

GRACE_S = int(os.environ.get("AUTOSTEALTH_GRACE_S", "480"))
IDLE_PR_S = int(os.environ.get("AUTOSTEALTH_IDLE_PR_S", "360"))


def log(*a):
    with open(os.path.join(HERE, "wake.log"), "a") as f:
        f.write(time.strftime("%F %T ") + "AUTOSTEALTH " + " ".join(map(str, a)) + "\n")


def parse_hms_today(hms: str) -> float:
    now = datetime.datetime.now()
    hh, mm, ss = map(int, hms.split(":"))
    dt = now.replace(hour=hh, minute=mm, second=ss, microsecond=0)
    if dt > now + datetime.timedelta(minutes=5):
        dt -= datetime.timedelta(days=1)
    return dt.timestamp()


def last_pr_ts() -> float:
    best = 0.0
    ours = os.path.join(RACE, "ours.txt")
    if os.path.exists(ours):
        best = max(best, os.path.getmtime(ours))
    for path, pat in (
        (os.path.join(HERE, "llmprove.log"), re.compile(r"^(\d\d:\d\d:\d\d)\s+\S+\s+(?:FAST_PR|PR_VERIFIED)\b")),
        (os.path.join(RACE, "ahead.log"), re.compile(r"^(\d\d:\d\d:\d\d)\s+\S+\s+SUBMITTED\b")),
    ):
        if not os.path.exists(path):
            continue
        try:
            tail = subprocess.check_output(["tail", "-n", "120", path], text=True, errors="replace")
            for ln in reversed(tail.splitlines()):
                m = pat.match(ln)
                if m:
                    best = max(best, parse_hms_today(m.group(1)))
                    break
        except Exception:
            pass
    return best


def inbox_files() -> int:
    try:
        return sum(1 for e in os.scandir(INBOX) if e.is_file() and e.name.endswith(".json"))
    except OSError:
        return 0


def active_gen_children() -> int:
    try:
        pids = subprocess.check_output(
            ["pgrep", "-f", "^/opt/homebrew/.*Python -I .*famfeed.py|^/opt/homebrew/.*Python -I famfeed.py"],
            text=True,
        ).split()
    except subprocess.CalledProcessError:
        return 0
    cnt = 0
    for pid in pids:
        r = subprocess.run(["pgrep", "-P", pid], capture_output=True, text=True)
        cnt += len(r.stdout.split())
    return cnt


def main() -> int:
    t_start = time.time()
    quiet_streak = 0
    log(f"WATCH grace={GRACE_S}s idle_pr={IDLE_PR_S}s")
    while not os.path.exists(SLEEPING):
        time.sleep(30)
        if os.path.exists(SLEEPING):
            break
        if os.path.exists(DISABLE) or os.path.exists(os.path.join(HERE, "STOP")):
            quiet_streak = 0
            continue
        up_s = time.time() - t_start
        last_ts = last_pr_ts()
        idle_s = (time.time() - last_ts) if last_ts > 0 else up_s
        ib = inbox_files()
        gens = active_gen_children()

        if up_s >= GRACE_S and idle_s >= IDLE_PR_S and ib == 0 and gens == 0:
            quiet_streak += 1
            if quiet_streak >= 2:
                why = f"batch finished (no PR for {int(idle_s)}s, inbox=0, gens=0 after {int(up_s)}s awake)"
                log("SLEEP", why)
                subprocess.run(["/bin/bash", STEALTH_SH, "on"], capture_output=True, timeout=45)
                if os.path.exists(BRIDGE):
                    subprocess.run([
                        "python3", BRIDGE, "send", SONNET_NAME,
                        f"[autostealth] {why} -> entered STEALTH mode (`SLEEPING` on Mini + Air). `wake.py` is watching and will wake automatically only on a worthwhile wave (>=8 shippable units). Stay idle at 0 tokens unless `vigia2.sh` fires.",
                        "--no-reply",
                    ], capture_output=True, timeout=15)
                break
        else:
            quiet_streak = 0
    return 0


if __name__ == "__main__":
    sys.exit(main())
