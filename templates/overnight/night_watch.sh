#!/usr/bin/env bash
# night_watch.sh — Portable zero-token overnight guardian for Zama.
#
# Philosophy: mechanical self-healing first (0 tokens). Only wakes an optional AI CLI
# (`ZAMA_NIGHT_AGENT_CMD`) with strict cooldown when:
#   1. A zero-day uncovered wave lands in runs/zeroday_queue.jsonl, OR
#   2. The supervisor cannot be auto-healed, OR
#   3. Live PRs stall while rivals are actively shipping.
#
# Usage:
#   ./templates/overnight/night_watch.sh --once
#   ./templates/overnight/night_watch.sh
set -u

ZAMA_ROOT=$(cd "$(dirname "$0")/../.." && pwd -P)
LOG="$ZAMA_ROOT/runs/logs/night_watch.log"
LOCK="$ZAMA_ROOT/runs/.night_watch.lock"
STATE="$ZAMA_ROOT/runs/.night_watch_last_agent"
INTERVAL="${ZAMA_NIGHT_INTERVAL:-180}"
AGENT_COOLDOWN="${ZAMA_NIGHT_AGENT_COOLDOWN:-1200}"
AGENT_CMD="${ZAMA_NIGHT_AGENT_CMD:-}"  # e.g.: 'claude -p --model opus --effort medium'

mkdir -p "$(dirname "$LOG")"
log() { echo "$(date '+%Y-%m-%d %H:%M:%S') $*" >> "$LOG"; }

check_once() {
  local issues=()

  # 1. Deterministic self-heal: ensure supervisor is running (0 tokens)
  local vigia_json
  vigia_json=$(cd "$ZAMA_ROOT" && python3 ./zama vigia --once --json 2>/dev/null || echo '{}')
  if echo "$vigia_json" | grep -q '"PIPE_CAIDO"'; then
    issues+=("supervisor_down")
    (cd "$ZAMA_ROOT" && python3 ./zama ship --submit --detach >/dev/null 2>&1) && log "AUTO_HEAL restarted supervisor" || true
  fi

  # 2. Check zero-day queue for genuinely uncovered theorem waves
  local zd_count=0
  if [ -f "$ZAMA_ROOT/runs/zeroday_queue.jsonl" ]; then
    zd_count=$(wc -l < "$ZAMA_ROOT/runs/zeroday_queue.jsonl" | tr -d ' ')
    if [ "${zd_count:-0}" -gt 0 ]; then
      issues+=("zeroday_waves=$zd_count")
    fi
  fi

  local summary="zeroday=$zd_count issues=${issues[*]:-none}"
  log "CHECK $summary"
  echo "$summary"

  [ "${1:-}" = "--once" ] && return 0

  # 3. Optional AI wake-up ONLY when configured, issues exist, and cooldown expired
  if [ "${#issues[@]}" -gt 0 ] && [ -n "$AGENT_CMD" ]; then
    local now last_ts
    now=$(date +%s)
    last_ts=$(cat "$STATE" 2>/dev/null || echo 0)
    if [ $((now - last_ts)) -ge "$AGENT_COOLDOWN" ]; then
      echo "$now" > "$STATE"
      log "WAKE_AGENT reason=${issues[*]}"
      local prompt="Zama overnight guardian detected: ${issues[*]}. Inspect runs/logs/ and runs/zeroday_queue.jsonl in $ZAMA_ROOT, fix the bottleneck or build a deterministic solver plugin from templates/solver_skeleton/, run make test, and summarize in <=8 lines."
      (cd "$ZAMA_ROOT" && eval "$AGENT_CMD \"\$prompt\"" >> "$LOG" 2>&1) || log "AGENT_EXIT_ERR rc=$?"
      log "AGENT_DONE"
    else
      log "AGENT_COOLDOWN_SKIP rem=$((AGENT_COOLDOWN - (now - last_ts)))s"
    fi
  fi
}

if [ "${1:-}" = "--once" ]; then
  check_once --once
  exit 0
fi

if ! mkdir "$LOCK" 2>/dev/null; then
  old_pid=$(cat "$LOCK/pid" 2>/dev/null || echo "")
  if [ -n "$old_pid" ] && kill -0 "$old_pid" 2>/dev/null; then
    exit 0
  fi
  rm -rf "$LOCK" && mkdir "$LOCK"
fi
echo $$ > "$LOCK/pid"
trap 'rm -rf "$LOCK"' EXIT

log "START pid=$$ interval=${INTERVAL}s cooldown=${AGENT_COOLDOWN}s"
while [ ! -f "$ZAMA_ROOT/runs/STOP_NIGHT_WATCH" ]; do
  check_once || true
  sleep "$INTERVAL"
done
log "STOP"
