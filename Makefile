PYTHON ?= python3

.PHONY: help init build test bench doctor solvers verify-fixture ui ship clean

help:
	@echo "Zama targets:"
	@echo "  make init            Create .env from .env.example"
	@echo "  make build           Compile all native C/C++20 deterministic solvers"
	@echo "  make test            Run full unit & integration test suite"
	@echo "  make bench           Run reproducible 10-unit value6 (HasCircuitSize 6) benchmark"
	@echo "  make doctor          Check local tools, upstream repo, and solvers"
	@echo "  make solvers         List registered deterministic solvers"
	@echo "  make verify-fixture  Run local Lean check on tests/fixtures/sample_value6.json"
	@echo "  make ui              Open live terminal dashboard"
	@echo "  make ship            Launch full stack (dry-run; use './zama ship --submit' to submit)"
	@echo "  make clean           Remove build binaries and local runtime artifacts"

init:
	$(PYTHON) ./zama init

build:
	$(PYTHON) ./zama solvers --build

test:
	$(PYTHON) -m unittest discover -s tests -v

bench:
	$(PYTHON) ./zama bench

doctor:
	$(PYTHON) ./zama doctor

solvers:
	$(PYTHON) ./zama solvers

verify-fixture:
	$(PYTHON) ./zama run --row tests/fixtures/sample_value6.json

ui:
	$(PYTHON) ./zama ui

ship:
	$(PYTHON) ./zama ship

clean:
	rm -f solvers/foud6/foud6 solvers/foud6/foud6nb solvers/foud6/foud6split solvers/onerow/minc solvers/onerowl/one_livel solvers/sixl/six_livel solvers/value6/cgp6 solvers/value6/cgp6_fast solvers/value6/lowu_gen solvers/value6/v6front solvers/value7/ub7/cgp7
	rm -rf work/ ledger/ .zama_run/
