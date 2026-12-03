#!/usr/bin/env python3
import os, subprocess, sys
# External generator (not vendored): set ZAMA_ONEGEN in .env. See docs/ARCHITECTURE.md "External deps".
GEN = os.path.expanduser(os.environ.get("ZAMA_ONEGEN") or "~/pequalnp-auto/pipeline/sol/onegen.py")
if not os.path.isfile(GEN):
    print(f"missing external generator {GEN} (set ZAMA_ONEGEN)", file=sys.stderr)
    sys.exit(1)
raise SystemExit(subprocess.run([sys.executable, GEN, *sys.argv[1:]]).returncode)
