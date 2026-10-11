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

### W6.5 restructuring outcome (2026-10-07)

All pairs below were measured the same day, one run after the other, as cold `Origin` checks with `--profile=modules`.

- **StageOrders.** `famStep` is sealed with the read lemma `famStep-rel` (cb5004b4). The module went from 3.9 s to about 1.7 s, so the per-module gate against main holds everywhere.
- **P1** (24b69f96, cf46d672). Duplicated helpers now have single homes:
  - `recΩ`, `absurd♯` and the sheaf lemmas in Base.DoubleNegationSheaf;
  - `Path♯` and `nullPath` in V.Hierarchy;
  - `L≡` and `nullPathL` in L.Constructible;
  - `isL-ord` and `ordL` in L.Ordinal.Stages;
  - `extract⟪⟫` in V.Presentation;
  - `pair-law` in CardinalSquareLaw;
  - `null≺` in OrderType.
  - Net −294 overlay lines.
- **P3** (d8442e92, 3f094c99).
  - `abs₀` and `σ₁-up` are instances of `preservation` and `preservation-up` along the restriction morphism; SatTransfer is an instance of `Elementary`. Both live in FOL.Hyperdoctrine.
  - **Cost.** For the whole tree, 201.2 s became 203.2 s, within noise. SkolemHull itself went from 4.4 s to 5.2 s on a warm stage; the increase is module-application overhead. That is about 1.24× main, within the gate.
- **P4** (dcf5cc1b). `renameFo` and `renameTm` are substitutions, and `⊨-rename` comes from the substitution lemma. The pair measured 209.6 s and 207.0 s, which is neutral.
- **P2** (one shared `AbsL` instance exported by L.Constructible) is **not adopted**. A gut test on the three heaviest consumers changed them by −0.1, +0.1 and −0.07 s, and untouched modules had a median ratio of 0.995. The approval required a measured benefit.
- **Machine drift.** On this machine, cold totals for one tree drift by about 3 % within a session (201 s to 212 s). Compare only runs taken side by side.

## W7 cutover (2026-10-07)

- The overlay chapters are merged into `src/`. `Base.Classical`, `V.Smallness`
  and `site/host-lem-inventory.json` are deleted, and the host-LEM gate is strict.
- The overlay copies, `Frontier.agda` and the stage scripts are removed; the
  stage route above is history. `PositivityProbe.agda` and
  `_w0/WellFoundedSheaf.agda` remain in `dev/resizing/next/` as probe evidence.
  They import only `src/` modules: from that directory, check them with the
  pinned compiler and `-i . -i ../../../src` plus the cubical library.
- `make typecheck` after the cutover: exit 0, 205.88 s real, 105 `Checking`
  lines (an incremental run, not a cold baseline).

## Stage-3 measurement (2026-10-08, `8969a58f` plus doc edits)

- `make typecheck-cold`: exit 0, 191.59 s real (190.36 s user), peak RSS
  1,651,261,440 B (≈1.54 GiB), 122 `Checking` lines. Same machine as W6.5,
  where main measured 232.2 s / 1.63 GiB; not a paired run (handbook Q-14).
- `count-agda.py`: 122 modules, 26,828 nonblank code lines.
- Import graph: 122 chapters, 1,739 direct imports, 230 reduced edges,
  longest chain 33 modules (README convention: Origin included, nodes counted).

## Concept-interface round regression (2026-10-08)

- `aec30f8a` moved the sealed helpers `numS`, `memS` and `prS` (and their `-fst`
  lemmas, proved by `refl` inside the `opaque` block) out of
  L.Choice.LimitStageOrder and EarliestDisagreement into the parameterized
  module L.Coding.Expressions.
- LimitStageOrder went from 1.1 s to about 240 s. Four definitions,
  `Described.Order`'s `split-in`, `same-in`, `lower-in` and `inner-in`, took
  about 60 s each under `--profile=definitions`. The whole-book cold time rose
  from 191.6 s to 435 s.
- Bisection with `git archive` trees localized it:
  - `5a1bdd76`: 1.1 s.
  - `aec30f8a`: 245 s.
  - `aec30f8a` with the old LimitStageOrder: 1.1 s.
  - Current tree with a local `opaque` block: 1.1 s.
- The same `opaque` definitions reached through the module application
  `L.Coding.Expressions {ℓ} Ωr` do not behave like a local seal. Both chapters
  now keep their own sealed copies again.
- `make typecheck-cold` afterwards: 186.95 s real, peak RSS 1,526,808,576 B
  (≈1.42 GiB), 122 `Checking` lines, exit 0. This includes E, the shared
  `Table` for L.Hierarchy and OrderTable.
- Rule of thumb: do not consolidate sealed helpers that consumers use in heavy
  `⊨` goals into a parameterized module without a per-module profile.

## Ω♯-resizing adoption (2026-10-08, on `3e38e49a`)

Cold `Origin` checks, one process, `--profile=modules`, private code-only
staging in the session scratchpad, no other Agda process running.

| Run | Tree | Real | Profile total | Peak RSS |
| --- | --- | --- | --- | --- |
| before | `3e38e49a` | 184.74 s | 184,444 ms | 1,689,190,400 B |
| after1 | migrated, `∈-small` transparent | 199.12 s | 198,970 ms | 1,678,753,792 B |
| after2 | `∈-small` sealed | 192.35 s | 192,248 ms | 1,782,530,048 B |
| after3 | final code | 190.72 s | 190,577 ms | 1,730,101,248 B |
| before2 | `3e38e49a`, run right after after3 | 191.71 s | 191,605 ms | 1,596,866,560 B |

- after1: `L.CardinalAbove` went from 0.39 s to 9.73 s, almost all in
  `Hartogs.NoInj.R-trans` (`goal` 4.6 s, `h1'` 3.1 s): `_∈ₛ_` had become the
  transparent, `elimProp`-defined `∈-small`, unfolded at every comparison
  between projected members (handbook S-1, C-27). Sealing `∈-small` in
  `V.Hierarchy` brought it to 0.43 s.
- after3 against the paired before2: the whole book is within noise
  (190.72 s against 191.71 s). Above 1.1x only the modules with new content:
  `Base.InternalClassical` 0.10 → 0.39 s, `V.Hierarchy` 0.15 → 0.48 s,
  `V.Model` 0.19 → 0.63 s, `FOL.ZFModel` 0.12 → 0.20 s, and
  `L.WellOrder.Base` 0.12 → 0.13 s.
- `make typecheck-cold` afterwards: exit 0, 189.00 s real, 122 `Checking` lines.
