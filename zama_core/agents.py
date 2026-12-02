"""Model-agnostic AI provider adapters (Ollama, OpenAI-compatible HTTP, Claude CLI, Codex CLI).

Only invoked when deterministic solvers do not match or fail on a gap.
"""
from __future__ import annotations

import json
import re
import shutil
import subprocess
import time
import urllib.request
from dataclasses import dataclass
from typing import Any

from .config import Config


@dataclass
class AgentResponse:
    ok: bool
    provider: str
    model: str
    lean_code: str
    raw_text: str
    elapsed_s: float
    error: str = ""


def _extract_lean_block(text: str) -> str:
    m = re.search(r"```(?:lean4|lean)?\s*\n(.*?)```", text, re.DOTALL)
    return m.group(1).strip() if m else text.strip()


def build_proof_prompt(unit_id: str, statement: str, prior_error: str = "") -> str:
    extra = f"\nPrevious verification failed with:\n{prior_error}\nFix the proof.\n" if prior_error else ""
    return (
        f"You are proving a Lean 4 theorem for pequalnp.com (unit {unit_id}).\n"
        "Rules (strict):\n"
        "- Return ONLY a single complete Lean 4 file inside a ```lean code block.\n"
        "- No sorry, no native_decide, no extra axioms.\n"
        "- Imports only at the top; never write the word 'import' later.\n"
        "- Only the 4 limit set_options are allowed, and ONLY as 'set_option <opt> <val> in'.\n"
        "- Keep file size under 512 KiB.\n"
        f"{extra}\n"
        "Target statement / template:\n"
        f"{statement}\n"
    )


def _call_ollama(cfg: Config, prompt: str, timeout_s: int) -> AgentResponse:
    t0 = time.monotonic()
    url = f"{cfg.ollama_host}/api/generate"
    payload = json.dumps({"model": cfg.ollama_model, "prompt": prompt, "stream": False}).encode("utf-8")
    req = urllib.request.Request(url, data=payload, headers={"Content-Type": "application/json"}, method="POST")
    try:
        with urllib.request.urlopen(req, timeout=timeout_s) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        raw = str(data.get("response", ""))
        return AgentResponse(True, "ollama", cfg.ollama_model, _extract_lean_block(raw), raw, time.monotonic() - t0)
    except Exception as e:
        return AgentResponse(False, "ollama", cfg.ollama_model, "", "", time.monotonic() - t0, str(e))


def _call_openai_compat(cfg: Config, prompt: str, timeout_s: int) -> AgentResponse:
    t0 = time.monotonic()
    if not cfg.openai_base_url or not cfg.openai_model:
        return AgentResponse(False, "openai", cfg.openai_model, "", "", 0.0, "OPENAI_BASE_URL/OPENAI_MODEL not set")
    url = f"{cfg.openai_base_url}/chat/completions"
    headers = {"Content-Type": "application/json"}
    if cfg.openai_api_key:
        headers["Authorization"] = f"Bearer {cfg.openai_api_key}"
    payload = json.dumps({
        "model": cfg.openai_model,
        "messages": [{"role": "user", "content": prompt}],
        "temperature": 0.2,
    }).encode("utf-8")
    req = urllib.request.Request(url, data=payload, headers=headers, method="POST")
    try:
        with urllib.request.urlopen(req, timeout=timeout_s) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        raw = str(data["choices"][0]["message"]["content"])
        return AgentResponse(True, "openai", cfg.openai_model, _extract_lean_block(raw), raw, time.monotonic() - t0)
    except Exception as e:
        return AgentResponse(False, "openai", cfg.openai_model, "", "", time.monotonic() - t0, str(e))


def _call_cli(provider: str, cmd: list[str], prompt: str, timeout_s: int) -> AgentResponse:
    t0 = time.monotonic()
    if not shutil.which(cmd[0]):
        return AgentResponse(False, provider, provider, "", "", 0.0, f"binary '{cmd[0]}' not on PATH")
    try:
        proc = subprocess.run(cmd, input=prompt, capture_output=True, text=True, timeout=timeout_s)
        elapsed = time.monotonic() - t0
        if proc.returncode != 0:
            err = (proc.stderr.strip() or proc.stdout.strip() or f"rc={proc.returncode}")[:300]
            return AgentResponse(False, provider, provider, "", proc.stdout, elapsed, err)
        raw = proc.stdout
        return AgentResponse(True, provider, provider, _extract_lean_block(raw), raw, elapsed)
    except subprocess.TimeoutExpired:
        return AgentResponse(False, provider, provider, "", "", time.monotonic() - t0, f"timeout after {timeout_s}s")


def dispatch_agent(cfg: Config, unit_id: str, statement: str, prior_error: str = "", timeout_s: int = 180) -> AgentResponse:
    """Try configured AI providers in order until one produces a Lean candidate."""
    if not cfg.ai_providers:
        return AgentResponse(False, "none", "", "", "", 0.0, "no ZAMA_AI_PROVIDERS configured")

    prompt = build_proof_prompt(unit_id, statement, prior_error)
    last_err = "no providers tried"
    for prov in cfg.ai_providers:
        if prov == "ollama":
            res = _call_ollama(cfg, prompt, timeout_s)
        elif prov == "openai":
            res = _call_openai_compat(cfg, prompt, timeout_s)
        elif prov == "claude":
            res = _call_cli("claude", ["claude", "-p", "--output-format", "text"], prompt, timeout_s)
        elif prov == "codex":
            res = _call_cli("codex", ["codex", "exec", "-"], prompt, timeout_s)
        else:
            res = AgentResponse(False, prov, "", "", "", 0.0, f"unknown provider '{prov}'")
        if res.ok and res.lean_code:
            return res
        last_err = f"{prov}: {res.error}"
    return AgentResponse(False, ",".join(cfg.ai_providers), "", "", "", 0.0, last_err)
