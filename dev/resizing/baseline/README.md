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
