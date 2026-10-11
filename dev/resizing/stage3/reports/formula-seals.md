# Sealing the tower, closure and table formulas (2026-10-11)

Scope: seal `towerAt` (L.Coding.EnvironmentTower), `closedAt` (L.Coding.Closure) and `tableAt`
(L.Coding.SatisfactionClauses) at birth, each with read lemmas at the definition site, and keep
each seal only if it pays. Working tree: `research/resizing` at `00636b86` plus the uncommitted
edits listed below. Method and rule IDs follow `dev/cubical-agda-performance.md` and the two
previous reports, `perf-baseline.md` and `shared-satisfaction.md`.

## Result

| metric | HEAD `00636b86` | final tree |
|---|---|---|
| nonblank Agda code lines (`count-agda.py`) | 26,933 | **26,975** (+42) |
| `make typecheck-cold`, Agda real | 143.89 / 143.72 s (previous report); same-session control 146.53 s | **124.03 / 128.19 s** |
| peak RSS | 1.43 to 1.52 GiB (previous report); same-session control 1,773,010,944 B = 1.651 GiB | **1,796,112,384 B / 1,803,386,880 B = 1.673 / 1.680 GiB** |

Decision: **all three seals kept.** The cold check is 15.7 to 22.5 s faster (11 % to 15 %), well
beyond the Q-10 floor. The sum of the paired per-module deltas (-2.78, -3.44 and -14.44 s, total
-20.7 s) predicts the same gain. No module got slower beyond its noise floor in any pairing.
Peak RSS is +23 to +30 MB (+1.3 % to +1.7 %) against the same-session HEAD control. That is
inside the GC-phase band above 1 GB (H-14), so peak memory is unchanged. The higher absolute RSS
of this session, compared with the previous report's figures, affects HEAD as well.

The five hot rows are gone. Each one was a witness tuple whose components restate
`⟨ ev ν E C T b γ ⊨ towerAt … ⟩♯`, `⊨ closedAt …` and `⊨ tableAt …` at the 14-slot
environment. Checking the tuple evaluated the satisfaction of the three transparent formulas
(C-15, S-3). The profile attributes most of the cost to `tableAt`:

| row (`--profile=definitions`, cold, deps warm) | HEAD | + `towerAt` | + `closedAt` | + `tableAt` (final) |
|---|---|---|---|---|
| `NameComparison.graphAt-value` | 4,867 ms | 4,225 | 3,981 | 68 |
| `DefinablePowerSet.graphAt-holds` | 4,927 ms | 4,242 | 4,024 | 64 |
| `UniformSatisfaction.exists` | 4,683 ms | 4,042 | 3,850 | 57 |
| `SatisfactionGraph.graphOn-out` | 2,067 ms | 1,769 | 1,550 | 162 |
| `SatisfactionGraph.graphOn-in` | 1,997 ms | 1,736 | 1,510 | 117 |
| module totals: NameComparison / DefinablePowerSet / UniformSatisfaction / SatisfactionGraph | 9.05 / 9.98 / 6.14 / 5.63 s | 8.43 / 9.35 / 5.48 / 5.10 | 8.25 / 7.93 / 5.27 / 4.64 | 4.25 / 4.01 / 1.50 / 1.92 |

The `closedAt` seal also removed about 0.45 s each from the DefinablePowerSet rows `step`, `fill`
and `read` (1,164 / 1,039 / 1,080 ms to 716 / 697 / 652 ms). They read a satisfaction graph whose
type restates `closedAt`. Those three rows remain the largest in that module, at 0.66 to 0.77 s.

## Method

All Agda runs used the repository compiler with `GHCRTS="-A64m -I0 -M8g"`, one Agda process at a
time. Every timed run was preceded by a `pgrep` wait loop, so no other `agda` or `outcrop-agda`
process was running. Per-module figures follow Q-8: the module's own interface is removed and
dependencies are warm. Every run printed exactly one `Checking <Module>` line and exited 0.
Pairings use code-only staged snapshots (`outcrop agda-stage --code-only`) with copy-on-write
clones of the interface cache (T-1), in the order A, B, B, A (Q-11). The noise floor per module
is max(0.5 s, 5 %) (Q-10). Load averages were 3 to 6 from other desktop processes. Scripts and
raw logs are in the scratch directory `.../scratchpad/seals/` (`pair.sh`, `defprof.sh`,
`summ.py`, `unseal.py`, `pair-*.log`, `defprof-*.log`, `cold-*.log`, `head-control.*`).

The seals were applied in the order `towerAt`, `closedAt`, `tableAt`. Each one was measured
against the tree with the previously kept seals. After all three, each of the first two was
removed again on a staged copy of the final tree, to check that it still pays there (S-14,
Q-19).

### Baseline (HEAD)

Single-series control, A = B = HEAD (two cold runs per module, seconds):

| module | run 1 | run 2 |
|---|---|---|
| L.Coding.EnvironmentTower | 4.07 | 4.08 |
| L.Coding.Closure | 1.20 | 1.21 |
| L.Coding.SatisfactionClauses | 0.98 | 0.97 |
| L.Choice.NameComparison | 9.37 | 9.39 |
| L.Coding.UniformSatisfaction | 6.27 | 6.25 |
| L.Coding.SatisfactionGraph | 5.72 | 5.71 |
| L.Coding.DefinablePowerSet | 10.44 | 10.46 |
| L.Coding.CodeDomainAdequacy | 10.03 | 10.17 |
| L.Coding.PinnedRecursion | 6.46 | 6.47 |
| L.GCH.AdequateStages | 1.68 | 1.68 |
| L.GCH.SatisfactionDescription | 1.98 | 1.98 |
| L.GCH.HierarchyDescription | 5.01 | 5.04 |
| L.Coding.CodeShape | 2.30 | 2.29 |
| L.Coding.SlotClosure | 1.49 | 1.49 |
| L.Coding.CodeSet | 3.29 | 3.30 |
| L.Coding.FormulaRecovery | 1.40 | 1.40 |
| L.Coding.SubformulaClosure | 0.94 | 0.92 |
| L.Coding.SatisfactionClauseSemantics | 5.28 | 5.28 |
| L.Choice.NameComparisonAdequacy | 5.98 | 6.00 |
| L.Choice.OrderTable | 1.80 | 1.81 |
| **sum** | **96.15** | **96.26** |

The within-series spread is at most 0.14 s per module.

### `towerAt`: kept

Paired means (A = HEAD, B = `towerAt` sealed), seconds:

| module | A | B | delta | verdict |
|---|---|---|---|---|
| L.Coding.EnvironmentTower (producer) | 4.13 | 4.14 | +0.01 | flat |
| L.Choice.NameComparison | 9.48 | 8.79 | -0.69 | better |
| L.Coding.UniformSatisfaction | 6.25 | 5.57 | -0.68 | better |
| L.Coding.SatisfactionGraph | 5.75 | 5.19 | -0.56 | better |
| L.Coding.DefinablePowerSet | 10.52 | 9.69 | -0.83 | better |
| L.Coding.CodeDomainAdequacy | 10.09 | 10.06 | -0.03 | flat |
| L.Coding.PinnedRecursion | 6.46 | 6.40 | -0.06 | flat |
| L.GCH.AdequateStages | 1.67 | 1.68 | +0.01 | flat |
| L.GCH.SatisfactionDescription | 1.98 | 1.98 | 0.00 | flat |
| L.GCH.HierarchyDescription | 5.03 | 5.01 | -0.02 | flat |
| L.Choice.NameComparisonAdequacy | 6.01 | 6.05 | +0.04 | flat |
| **sum** | **67.36** | **64.58** | **-2.78 (-4.1 %)** | |

Peak RSS of NameComparison rose from 823 to 1,001 MB in this step. After the `tableAt` seal it
was 675 MB.

### `closedAt`: kept

Paired means (A = `towerAt` sealed, B = `towerAt` and `closedAt` sealed):

| module | A | B | delta | verdict |
|---|---|---|---|---|
| L.Coding.Closure (producer) | 1.22 | 1.23 | +0.01 | flat |
| L.Coding.CodeShape | 2.30 | 2.27 | -0.03 | flat |
| L.Coding.SlotClosure | 1.48 | 1.48 | 0.00 | flat |
| L.Coding.CodeSet | 3.27 | 2.69 | -0.58 | better |
| L.Coding.FormulaRecovery | 1.40 | 1.41 | +0.01 | flat |
| L.Coding.SubformulaClosure | 0.93 | 0.93 | 0.00 | flat |
| L.Coding.SatisfactionGraph | 5.18 | 4.71 | -0.47 | flat (just under 0.5 s) |
| L.Coding.CodeDomainAdequacy | 10.02 | 9.55 | -0.47 | flat (4.7 %) |
| L.Coding.PinnedRecursion | 6.42 | 6.41 | -0.01 | flat |
| L.Choice.NameComparison | 8.86 | 8.64 | -0.21 | flat |
| L.Coding.UniformSatisfaction | 5.59 | 5.32 | -0.27 | flat |
| L.Coding.DefinablePowerSet | 9.71 | 8.31 | -1.40 | better |
| **sum** | **56.39** | **52.95** | **-3.44 (-6.1 %)** | |

### `tableAt`: kept

Paired means (A = `towerAt` and `closedAt` sealed, B = all three sealed):

| module | A | B | delta | verdict |
|---|---|---|---|---|
| L.Coding.SatisfactionClauses (producer) | 0.99 | 1.00 | +0.01 | flat |
| L.Coding.SatisfactionGraph | 4.71 | 1.98 | -2.73 | better |
| L.Coding.SatisfactionClauseSemantics | 5.33 | 5.33 | 0.00 | flat |
| L.Coding.PinnedRecursion | 6.43 | 6.41 | -0.02 | flat |
| L.GCH.SatisfactionDescription | 1.98 | 1.99 | +0.01 | flat |
| L.GCH.HierarchyDescription | 5.03 | 5.08 | +0.06 | flat |
| L.Choice.NameComparison | 8.64 | 4.62 | -4.02 | better |
| L.Coding.UniformSatisfaction | 5.33 | 1.57 | -3.75 | better |
| L.Coding.DefinablePowerSet | 8.30 | 4.34 | -3.96 | better |
| L.Choice.NameComparisonAdequacy | 6.05 | 6.05 | 0.00 | flat |
| L.Choice.OrderTable | 1.82 | 1.81 | -0.01 | flat |
| **sum** | **54.62** | **40.18** | **-14.44 (-26.4 %)** | |

L.Choice.OrderTable was measured because the brief lists it. Its `tableAt` is the unrelated
field `RB.tableAt` of L.Hierarchy, and the chapter does not import L.Coding.SatisfactionClauses.

### Do the first two seals still pay with `tableAt` sealed?

On staged copies of the final tree, `towerAt` and then `closedAt` were made transparent again.
Each definition moved out of its `opaque` block, and its read lemmas stayed opaque under a dummy
`unfolding` name. Paired means (A = final tree, B = one seal removed):

| removed seal | modules | A | B | delta |
|---|---|---|---|---|
| `towerAt` | the 11 modules of the `towerAt` table | 47.57 | 50.28 | +2.71 (NameComparison +0.79, UniformSatisfaction +0.73, SatisfactionGraph +0.54, DefinablePowerSet +0.75; others flat) |
| `closedAt` | the 12 modules of the `closedAt` table | 38.73 | 42.26 | +3.53 (DefinablePowerSet +1.54, CodeSet +0.59, CodeDomainAdequacy +0.52; others flat) |

Both seals still pay against the final tree. This is unlike `StepAt` in the previous round.

## Changes

### Seals and read lemmas (S-1, S-3, S-6, S-7, S-12, S-13)

Each formula is `opaque` where it is born. An `opaque unfolding X` block directly after it holds
two read lemmas, both identities at a variable environment, in the satAt-out/satAt-in style of
L.GCH.SatisfactionDescription. The lemmas state the conjuncts in the shape that consumers
project or assemble (S-6):

| chapter | sealed | read lemmas (in `unfolding`) | also moved into the block |
|---|---|---|---|
| L.Coding.EnvironmentTower | `towerAt` (top level) | `towerAt-out` (the base, upward and downward clauses as a triple), `towerAt-in` | `Δ₀-towerAt` |
| L.Coding.Closure | `closedAt` (inside `module _ {n}`) | `closedAt-out`, `closedAt-in` (satisfaction of the seven-clause conjunction) | none |
| L.Coding.SatisfactionClauses | `tableAt` (top level) | `tableAt-out` (`Clause.total`, `Clause.onC`, `Clause.ten` as a triple), `tableAt-in` | `Δ₀-tableAt` |

SatisfactionClauses was purely syntactic until now. Its read lemmas need `_⊨_` from
`L.Constructible` (already imported, one name added) and `⟨_⟩♯` from `Base.DoubleNegationSheaf`
(one new import line). Both chapters precede it in reading order.

### Consumers

- **Projections through `-out`:**
  - TowerRead (EnvironmentTower) reads `hbase`/`hup`/`hdown` through `towerAt-out`.
  - CodeShape `Peel.fill` uses `closedAt-out C γ hcl`.
  - PinnedRecursion `pinned` uses `closedAt-out C γ hcl`, and `hTot`/`hTen` use `tableAt-out`.
  - SatisfactionDescription `hTot`/`hOn` use `tableAt-out`.
- **Construction through `-in`:**
  - TowerHolds `holds` uses `towerAt-in`.
  - SubformulaClosure `closedOf`, SlotClosure `slotClosed` and CodeDomainAdequacy `hcl`/`closed`
    use `closedAt-in`.
  - PinnedRecursion `SatHoldsC.holds` uses `tableAt-in`.
- **One site under `unfolding`:** L.GCH.HierarchyDescription computes `Δ₀-inner = checkΔ₀ inner tt`
  and `count-three = refl` over a large formula that contains `towerAt` and `tableAt`. Both
  blocks already unfolded `inner satAt defAt`. They now unfold `inner satAt defAt towerAt
  tableAt`. A compositional Δ₀ proof would have meant a large rewrite. The two blocks contain
  only these two syntactic computations, so the body is re-exposed only there. This adds the
  import `L.Coding.SatisfactionClauses using ( tableAt )` and `towerAt` to the existing
  EnvironmentTower import. HierarchyDescription measured flat (+0.06 s, -0.02 s).
- Unchanged: CodeSet, FormulaRecovery, SatisfactionGraph, UniformSatisfaction, NameComparison,
  DefinablePowerSet and AdequateStages only pass the satisfactions through.

### Prose (T-15 without `-- perf:` comments, per the brief)

- **Opacity sentence.** Each sealed definition has the opacity sentence of `DefAt`, in all three
  languages. For `towerAt` the six-line fence would have broken the fence-size rule, so it is
  split after the signature, with the sentence between, as `satGraphOn` does.
- **Read-lemma blocks.** Each block opens with a trilingual sentence that names the definition it
  unfolds. Each read lemma has a **Theorem** paragraph before its signature and a **Proof**
  paragraph before its body.
- **Consumer prose.** Paragraphs that described taking the hypothesis apart, or putting it
  together, now name the read lemma, in all three languages.
- **Other text.** The HierarchyDescription sentences listing the unfolded definitions were
  extended. The SatisfactionClauses recap mentions the readings.
- **Style.** No em dashes, Japanese in plain style, no new inline LaTeX.
- **Untouched.** Glossary, catalog, `human_reviewed` flags, Origin and FOL.Syntax.

No postulate, hole, `TERMINATING` or `trustMe`. `--safe` is unchanged. No statement re-exported
by Origin changed.

## Gates

| gate | exit |
|---|---|
| `make typecheck LOCAL_PARALLEL=0` | 0 (39 modules rechecked) |
| `make check` | 0 (92 and 614 unit tests OK, textbook-lint 0 errors) |
| `make milestone-lint` | 0 (122 source modules consumed by Origin) |
| `check-glossary.py --check` | 0 |
| `check-literary-exposition.py --check`, 10 changed chapters | 6 exit 0; 4 exit 1 with the same error count as HEAD |
| `lint-prose.py --check` on this report | 0 |
| `make typecheck-cold` ×2 | 0, 0 (123 `Checking` each) |

Literary errors, HEAD against final, with HEAD measured on a `git archive HEAD` export of the
whole repository:

- Closure, CodeDomainAdequacy, PinnedRecursion, SatisfactionClauses, HierarchyDescription and
  SatisfactionDescription: 0 against 0.
- CodeShape: 6 against 6.
- EnvironmentTower: 12 against 12.
- SlotClosure: 6 against 6.
- SubformulaClosure: 1 against 1.

All remaining findings are pre-existing `fence-size` findings in proofs that were not edited.
Running the checker on a HEAD file outside the repository adds four spurious
`preceding-exposition` and `fence-size` findings on the header fences, so the in-repository
export is the valid comparison.

Limitation: the `inline-agda-scope` lint needs fresh compiler evidence from an HTML build, which
was not run. Evidence is stale for 109 of 123 chapters before and after this change, so the new
inline mentions (`towerAt-out`, `closedAt-in`, `tableAt-out` and the others) are not checked by
it. Every one of them names a declared or imported identifier.

## Process notes

- `make check` runs its typecheck through the parallel driver (`AGDA_JOBS=2`), as the brief
  expects. It ran with no other Agda process on the machine.
- The first staged check of the `towerAt` seal failed in HierarchyDescription
  (`checkΔ₀ inner tt` stuck on `bounded (towerAt …)`), and the first check of the `tableAt` seal
  failed in SatisfactionDescription (`hT .fst` on the sealed formula) and then in
  HierarchyDescription. Each failure was fixed as described above before any timing.
- The final source was checked to stage to the same bytes as the measured staged tree
  (`diff -rq` of the code-only stages).
- The HEAD control cold run (146.53 s) was taken right after the two final runs, on a staged
  HEAD snapshot with its interfaces removed (`outcrop-agda src/Origin.lagda.md`). Its load
  average was 6.1, against 3.0 and 4.8 for the final runs.

## Files touched

- `src/L/Coding/EnvironmentTower.lagda.md`
- `src/L/Coding/Closure.lagda.md`
- `src/L/Coding/SatisfactionClauses.lagda.md`
- `src/L/Coding/CodeShape.lagda.md`
- `src/L/Coding/PinnedRecursion.lagda.md`
- `src/L/Coding/SubformulaClosure.lagda.md`
- `src/L/Coding/SlotClosure.lagda.md`
- `src/L/Coding/CodeDomainAdequacy.lagda.md`
- `src/L/GCH/SatisfactionDescription.lagda.md`
- `src/L/GCH/HierarchyDescription.lagda.md`
- `dev/resizing/stage3/reports/formula-seals.md` (this report)
