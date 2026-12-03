# Reference Native C++ Search Engines (`templates/engines/`)

Additional standalone C++17 search engines kept as reusable building blocks alongside the active plugins in `solvers/`:

| Source | Purpose |
|---|---|
| `cgp6_1not.cpp` | 6×6 upper-bound CGP circuit searcher restricted to `≤1 NOT` gate |
| `ge_nopt.cpp` | 6×6 `≤1 NOT` Bellman GE dynamic-programming lower-bound certifier (pairs with `templates/lean/six1not_ge_head.lean`) |
| `minc6.cpp` | 6×6 exact minimum monotone/non-monotone circuit searcher |
| `minc6p.cpp` | 5×5 / 6×6 one-active-row exact minimum circuit searcher |
| `minc6p2.cpp` | Extended `minc6p` searcher with deeper pruning |

Compile any engine with:
```bash
c++ -O3 -std=c++17 <engine>.cpp -o <engine>
```
