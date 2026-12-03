#!/usr/bin/env bash
# Install and start Zama as a macOS LaunchAgent (unattended overnight mode with caffeinate -is).
set -euo pipefail
ZAMA_ROOT=$(cd "$(dirname "$0")/../.." && pwd -P)
PY_BIN=$(command -v python3)
DST="$HOME/Library/LaunchAgents/local.zama-ship.plist"

mkdir -p "$HOME/Library/LaunchAgents" "$ZAMA_ROOT/runs/logs"
sed \
  -e "s|@ZAMA@|$ZAMA_ROOT|g" \
  -e "s|@PYTHON@|$PY_BIN|g" \
  -e "s|@HOME@|$HOME|g" \
  "$ZAMA_ROOT/templates/overnight/local.zama-ship.plist" > "$DST"

plutil -lint "$DST"
launchctl bootout "gui/$(id -u)/local.zama-ship" 2>/dev/null || true
launchctl bootstrap "gui/$(id -u)" "$DST"
echo "Installed LaunchAgent: $DST"
launchctl print "gui/$(id -u)/local.zama-ship" | grep -E '^\s*(state|pid|last exit code) =' || true
