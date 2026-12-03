# Verifiable Research Ledger & Wave Catalog (`ledger/`)

This folder contains the portable, SHA-256 verifiable research ledger and live `pequalnp.com` theorem catalog exported from production runs.

| File | Contents |
|---|---|
| `receipts.jsonl` | Portable receipt log exported via `./zama export ledger/receipts.jsonl` (every attempt hashed with `statement_sha256` so peers never repeat dead ends). Import into your local Zama SQLite DB with `./zama import ledger/receipts.jsonl`. |
| `waves.json` | 55 observed `pequalnp.com` theorem waves with normalized signatures, regex matchers, solver mappings, and `ZERODAY` status. |
| `shapes.json` | 212 distinct theorem statement shapes seen on `pequalnp.com` (first PR, author, shape predicates, and family classification). |

## Import into Your Local Zama Instance
```bash
./zama import ledger/receipts.jsonl
./zama ledger
```
