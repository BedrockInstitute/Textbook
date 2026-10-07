# Stage 0 alignment record (2026-10-06)

This is a working note for the categorical refactor, not a permanent proof of
any figure.

- **Branch.** `research/resizing` was fast-forwarded to `main` at `700b537e`.
  That commit adds `dev/cubical-agda-performance.md`.
- **Baseline.** Taken from README; main was not re-measured, at the user's
  request.
  - 2026-09-22: 25,931 nonblank code lines, 203.17 s fresh typecheck, 1.57 GiB
    peak RSS.
  - 2026-09-24: 120 chapters, 1,511 unique direct imports, 227 transitively
    reduced edges, longest chain 31.
- **Toolchain.** In this worktree it is a copy-on-write clone (`cp -c -R`, as
  in handbook T-1) of the main checkout's `_build/outcrop-agda` and
  `_build/dependencies`.
  - `make toolchain` verified the compiler identity by content and rebuilt
    nothing.
  - The compiler reports itself as "Agda 2.8.0-6b3b944-dirty".
- **Snapshots** (read-only exports of the current state, for comparison at
  W6.5):
  - `prerequisites-700b537e.json`: `scripts/site/reading_routes.py` (direct
    chapter prerequisites).
  - `graph-stats-700b537e.json`: 120 chapters, 1,506 direct imports, 226
    reduced edges, longest chain 30. The counting differs slightly from the
    README figures, which include Origin edges and count chain nodes. It also
    records the closure size and reverse-dependency count per chapter.
  - `count-agda-700b537e.json`: `scripts/gate/count-agda.py --json`, totalling
    25,912 nonblank code lines at `700b537e`.

## Overlay stage route (2026-10-06)

- `dev/resizing/next/typecheck-next.sh Frontier.agda` stages `src/` plus the
  overlay into `_build/next/src` and checks `Origin` cold in one process.
- On the unchanged book it took 208.68 s real (205.35 s user) with a
  1,794,965,504-byte (≈1.67 GiB) peak RSS, 121 `Checking` lines, exit 0.
- That is within noise of the README baseline (203.17 s, 1.57 GiB): the
  handbook H-14 records about 17 % peak-RSS spread above 1 GB.

## W6.5 re-measurement (2026-10-07)

Both runs were made the same day, one after the other, with no other Agda process (handbook Q-13). Each used a fresh staging root, with all book modules cold and cubical warm. Each was one process checking `Origin` with `--profile=modules`. Scripts are in the session scratchpad: `prof.sh` and `graph.py`.

| Tree | Modules | Direct imports | Reduced edges | Longest chain (nodes) | Cold check | Peak RSS |
| --- | --- | --- | --- | --- | --- | --- |
| `src` (main plus batch 1) | 122 | 1,514 | 228 | 32 | 232.2 s | 1.63 GiB |
| `src` ⊕ overlay (after the W6.5 fixes) | 122 | 1,744 | 234 | 33 | 211.6 s | 1.57 GiB |

- **Closure change.** `Base.Classical` and `V.Smallness` leave the Origin closure; `Base.SheafAccessibility` and `V.Constructions` join it.
- **Direct imports (+230).** Almost every L module now imports `Base.Impredicativity` and `Base.DoubleNegationSheaf`.
- **Per-module 1.25× gate**, against the main-tree profile of the same day:
  - `L.Choice.InternalWellOrder`: 35.7 s, then 45.2 s; cured to 40.9 s by typing `read`'s six continuations. Its hot spots `Pack.hg` and `Pack.packAll` (about 15 s and 18 s) are inherited unchanged from main.
  - `L.Choice.StageOrders`: 1.1 s, then 3.9 s. The chapter was rewritten (sheaf-valued order data built by `∈-rec`). The remaining 2.7 s is the one-time `orderData-step` floor (S-14). This is a recorded exception.
- **Modules at ≥ 2 % of the new tree:** InternalWellOrder 40.9 s, SatisfactionGraph 17.0, ConstructibleHull 10.9, DefinablePowerSet 10.0, CodeDomainAdequacy 9.9, NameComparison 8.9, HullCounting 7.6, CardinalSquareLaw 6.3, PinnedRecursion 5.9, Hierarchy 5.6, UniformSatisfaction 5.6, NameComparisonAdequacy 4.9 and SatisfactionClauseSemantics 4.8 s.
