#!/usr/bin/env bash
# Stop and remove the Zama macOS LaunchAgent.
set -euo pipefail
launchctl bootout "gui/$(id -u)/local.zama-ship" 2>/dev/null && echo "Stopped local.zama-ship" || echo "Not running"
rm -f "$HOME/Library/LaunchAgents/local.zama-ship.plist" && echo "Removed plist"
