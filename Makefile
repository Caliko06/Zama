PYTHON ?= python3

.PHONY: help init build test doctor solvers verify-fixture ui ship clean

help:
	@echo "Zama targets:"
	@echo "  make init            Create .env from .env.example"
	@echo "  make build           Compile all C++20 deterministic solvers"
	@echo "  make test            Run full unit & integration test suite"
	@echo "  make doctor          Check local tools, upstream repo, and solvers"
	@echo "  make solvers         List registered deterministic solvers"
	@echo "  make verify-fixture  Run local Lean check on tests/fixtures/sample_notcover6.json"
	@echo "  make ui              Open live terminal dashboard"
	@echo "  make ship            Launch full stack (dry-run; use './zama ship --submit' to submit)"
	@echo "  make clean           Remove build binaries and local runtime artifacts"

init:
	$(PYTHON) ./zama init

build:
	$(PYTHON) ./zama solvers --build

test:
	$(PYTHON) -m unittest discover -s tests -v

doctor:
	$(PYTHON) ./zama doctor

solvers:
	$(PYTHON) ./zama solvers

verify-fixture:
	$(PYTHON) ./zama run --row tests/fixtures/sample_notcover6.json

ui:
	$(PYTHON) ./zama ui

ship:
	$(PYTHON) ./zama ship

clean:
	rm -f solvers/foud6/foud6 solvers/onerow/minc solvers/onerowl/one_livel solvers/sixl/six_livel
	rm -rf runs/ __pycache__/ zama_core/__pycache__/ tests/__pycache__/ solvers/*/__pycache__/
