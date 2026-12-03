PYTHON ?= python3
AIR_DIR ?= ~/Zama
AIR_TARGET ?= $(shell awk -F= '/^ZAMA_FLEET=/{v=$$2; n=split(v,a,","); for(i=1;i<=n;i++){if(a[i] !~ /^local:/ && a[i] != ""){sub(/:[0-9]+(:[0-9]+)?$$/,"",a[i]); print a[i]; exit}}}' .env 2>/dev/null)
SSH_KEY ?= $(shell awk -F= '/^ZAMA_SSH_KEY=/{print $$2; exit}' .env 2>/dev/null)
SSH_OPTS := $(if $(strip $(SSH_KEY)),-i $(SSH_KEY),)

.PHONY: help init build tui test bench doctor solvers verify verify-fixture status flush-dry install-overnight sync-air ui ship clean

help:
	@echo "Zama targets:"
	@echo "  make init               Create .env from .env.example"
	@echo "  make build              Compile all native C/C++20 deterministic solvers"
	@echo "  make test               Run full unit & integration test suite"
	@echo "  make bench              Run reproducible 10-unit value6 (HasCircuitSize 6) benchmark"
	@echo "  make doctor             Check local tools, upstream repo, and solvers"
	@echo "  make solvers            List registered deterministic solvers"
	@echo "  make verify             CI-equivalent: clean clone of HEAD -> init, build, doctor tools, tests, test-solver (+Lean if PNP_REPO)"
	@echo "  make verify-fixture     Run local Lean check on tests/fixtures/sample_value6.json"
	@echo "  make status             Print one-shot live dashboard snapshot (non-interactive)"
	@echo "  make flush-dry          Preview locally staged HARD backlog units without submitting"
	@echo "  make install-overnight  Install & start macOS LaunchAgent (local.zama-ship)"
	@echo "  make sync-air           Rsync Zama code & solvers to remote Air host (AIR_TARGET)"
	@echo "  make ui                 Open live terminal dashboard"
	@echo "  make ship               Launch full stack (dry-run; use './zama ship --submit' to submit)"
	@echo "  make clean              Remove build binaries and local runtime artifacts"

init:
	$(PYTHON) ./zama init

build: tui
	$(PYTHON) ./zama solvers --build

tui:
	@if command -v rustc >/dev/null 2>&1; then \
		rustc -O tui/src/main.rs -o tui/zama-tui; \
	elif [ -x "$$HOME/.cargo/bin/rustc" ]; then \
		"$$HOME/.cargo/bin/rustc" -O tui/src/main.rs -o tui/zama-tui; \
	else \
		echo "[tui] rustc not found; ./zama ui will use Python fallback"; \
	fi

test:
	$(PYTHON) -m unittest discover -s tests -v

bench:
	$(PYTHON) ./zama bench

doctor:
	$(PYTHON) ./zama doctor

solvers:
	$(PYTHON) ./zama solvers

# CI-equivalent check of the COMMITTED tree (uncommitted edits are not tested).
# Full-Lean step runs only when PNP_REPO (env or this checkout's .env) points at a pequalnp clone.
VERIFY_PNP_REPO ?= $(or $(PNP_REPO),$(shell awk -F= '/^PNP_REPO=/{print $$2; exit}' .env 2>/dev/null))
verify:
	@set -e; d=$$(mktemp -d "$${TMPDIR:-/tmp}/zama-verify.XXXXXX"); \
	echo "[verify] clean clone -> $$d"; git clone -q "$(CURDIR)" "$$d/zama"; cd "$$d/zama"; \
	echo "[verify] make init";  $(MAKE) -s init >/dev/null; \
	echo "[verify] make build"; $(MAKE) -s build; \
	echo "[verify] doctor (tools + solver binaries; upstream/gh not required here)"; \
	out=$$($(PYTHON) ./zama doctor || true); echo "$$out" | grep -v '^\[OK' || true; \
	if echo "$$out" | grep '^\[FAIL\]' | grep -qvE '^\[FAIL\] (upstream|lean upstrm|gh) '; then echo "[verify] FAIL doctor"; exit 1; fi; \
	echo "[verify] unit tests"; $(PYTHON) -m unittest discover -s tests -q; \
	echo "[verify] test-solver notcover6 --no-lean"; $(PYTHON) ./zama test-solver notcover6 --row tests/fixtures/sample_notcover6.json --no-lean; \
	p="$(VERIFY_PNP_REPO)"; case "$$p" in "~/"*) p="$$HOME/$${p#\~/}";; esac; \
	if [ -n "$$p" ] && [ -x "$$p/tools/pnp.sh" ]; then \
		echo "[verify] full Lean: test-solver notcover6 (PNP_REPO=$$p)"; \
		PNP_REPO="$$p" $(PYTHON) ./zama test-solver notcover6 --row tests/fixtures/sample_notcover6.json; \
	else echo "[verify] SKIP full Lean (set PNP_REPO to a pequalnp clone)"; fi; \
	rm -rf "$$d"; echo "[verify] PASS"

verify-fixture:
	$(PYTHON) ./zama run --row tests/fixtures/sample_value6.json

status:
	$(PYTHON) ./zama ui --snapshot

flush-dry:
	$(PYTHON) ./zama flush --dry-run

install-overnight:
	@if [ "$$(uname -s)" = "Darwin" ]; then \
		./templates/overnight/install-launchd.sh; \
	else \
		echo "Non-macOS host detected. Install templates/overnight/zama-ship.service with systemd --user."; \
	fi

sync-air:
	@target="$(or $(strip $(AIR_TARGET)),air)"; \
	echo "[sync-air] syncing solvers & runtime to $$target:$(AIR_DIR)"; \
	rsync -az --delete \
		-e "ssh $(SSH_OPTS) -o BatchMode=yes -o ConnectTimeout=8" \
		--exclude '.git' --exclude '.env' --exclude 'runs' --exclude 'ledger.sqlite*' \
		--exclude '__pycache__' --exclude '*.pyc' --exclude '.DS_Store' \
		./ "$$target:$(AIR_DIR)/"

ui:
	$(PYTHON) ./zama ui

ship:
	$(PYTHON) ./zama ship

clean:
	rm -f tui/zama-tui solvers/foud6/foud6 solvers/foud6/foud6nb solvers/foud6/foud6split solvers/onerow/minc solvers/onerowl/one_livel solvers/sixl/six_livel solvers/value6/cgp6 solvers/value6/cgp6_fast solvers/value6/lowu_gen solvers/value6/v6front solvers/value7/ub7/cgp7 solvers/inc7/ub7/cgp7 solvers/inc7/kool/ko solvers/sixrow/ra/minc6p
	rm -rf work/ .zama_run/
