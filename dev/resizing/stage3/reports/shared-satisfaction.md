# One shared satisfaction instance for L (2026-10-11)

Scope: apply `FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans` once and let every chapter that used
that exact instance import the shared names, then re-evaluate the four seals of the previous
pass (`perf-baseline.md`). Working tree: `research/resizing` at `bc457a9b` plus the
uncommitted edits listed below. Rule IDs refer to `dev/cubical-agda-performance.md`.

## Result

| metric | HEAD `bc457a9b` | final tree |
|---|---|---|
| nonblank Agda code lines (`count-agda.py`) | 27,101 | **26,933** (-168) |
| `make typecheck-cold`, Agda real | 149.30 s (1 run); same-day control 146.94 s | **143.60 / 145.01 s** |
| peak RSS of `make typecheck-cold` | 1,619,296,256 B = 1.508 GiB | **1,632,485,376 B = 1.520 GiB** (both runs) |
| cold `--profile=modules`, total | 149,590 ms | 142,019 ms (before the StepAt unseal) |

Decision: **kept.** The change replaces 56 per-chapter applications of the absoluteness module by one, makes
the cold check 2.6 % to 5 % faster (diffuse, at the noise floor, see below), regresses no module beyond its noise
band, and every gate passes. One of the four seals (`StepAt`) became neutral and was removed;
the other three still pay and stay.

## The home: `L.Constructible`

The shared instance lives at the end of `L.Constructible`, in a new section "Satisfaction in the
constructible universe", right after `𝒮ʟ`, `isSheafL` and `nullPathL`:

```agda
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans using ( _⊨ᵐ_; ⟦_⟧ᵐ; abs₀ )
open AbsL public using ( abs₀ ) renaming ( _⊨ᵐ_ to _⊨_ ; ⟦_⟧ᵐ to ⟦_⟧ )
```

Consumers add `_⊨_` (and `⟦_⟧` or `abs₀` where used) to the `using` list of the
`L.Constructible` import they already have.

Why this home and not another:

- **It is where the arguments are born.** `isL` and `isL-trans` are defined there, and the
  chapter already defines the structure `𝒮ʟ` of the same restriction.
- **No new import edges, no reading-order change.** All 56 users already import
  `L.Constructible`. `L.Constructible` already depends on `FOL.Absoluteness` through
  `L.Definability`, so no new interface is loaded anywhere.
- **The other candidates fail a gate or add edges.**
  - `L.Absoluteness` already introduced the instance in prose, but it sits at catalog index 40,
    after five users (Separation 35, ExistentialReflection 36, FormulaReflection 37,
    Axioms.Full 38, Axioms.Power 39). `check-reading-order.py` would reject those imports, and
    moving the chapter would change the reading route.
  - `L.Axioms.Separation`, the first user in reading order, would make 55 chapters import an
    axiom chapter for their satisfaction relation, with new import edges for most of them.
- **M-16.** No new module, so no per-module header and interface cost.
- **M-7.** No re-exporting module is interposed. Consumers already apply `L.Constructible`, and
  the `using` lists copy only one to three names from it. The application count falls from 56 to
  one (M-6 class (a)). The copies per consumer fall from the whole `Single` module, or its
  `_⊨ᵐ_`, to one to three names (class (b)).
- **M-17.** `L.Constructible` has a high fan-out, so this edit re-elaborates all its dependents
  once. All 56 users are edited anyway, so the extra one-time cost is about 35 non-user
  dependents. The instance itself is narrowed to three names and is lazy (A-5). The module
  measured 0.81 s at HEAD and 0.80 s with the instance (paired runs below).

## Measurements

All Agda runs used the repository compiler with `GHCRTS="-A64m -I0 -M8g"`. Each run was the
only Agda process on the machine (checked with `pgrep -fl agda` before each batch; load averages
of 3 to 6 came from other desktop processes). Per-module figures follow Q-8: the module's own
interface is removed, the dependencies are warm, every run printed exactly one `Checking` line
and exited 0. The two arms are alternated A, B, B, A (Q-11). Staged code-only snapshots live in
the scratch directory `.../scratchpad/abs/` (`stage-head`, `stage-pilot`, `stage-full`,
`stage-no*`, `stage-final`), with all raw logs.

### Baseline (HEAD)

| run | command | result | exit |
|---|---|---|---|
| cold | `/usr/bin/time -l make typecheck-cold` | 149.30 s, 1,619,296,256 B, 123 `Checking` | 0 |
| profile | `outcrop-agda --profile=modules src/Origin.lagda.md`, staged HEAD, cold | 149,590 ms (wall 149.78 s) | 0 |

### Pilot (16 modules, the hot chain)

Converted: the home, `L.Coding.Model`, `L.Coding.Expressions`, `L.Coding.HierarchySequence`,
`L.Coding.DefinablePowerSet`, `L.Choice.NameComparison`, `L.Choice.OrderTable`,
`L.Choice.StageOrderAdequacy`, `L.Choice.NameComparisonAdequacy`,
`L.Choice.EarliestDisagreement`, `L.Hierarchy`, `L.Coding.CodeSet`,
`L.Choice.InternalWellOrder`, `L.Coding.SatisfactionGraph`, `L.Coding.PinnedRecursion` and
`L.GCH.SatisfactionDescription`. The pilot tree checked green on the first attempt. Mean of two
runs each:

| module | HEAD | pilot | delta |
|---|---|---|---|
| L.Constructible | 0.81 | 0.80 | -0.01 |
| L.Coding.Model | 1.51 | 1.46 | -0.05 |
| L.Coding.Expressions | 1.43 | 1.40 | -0.03 |
| L.Coding.HierarchySequence | 1.60 | 1.55 | -0.05 |
| L.Coding.DefinablePowerSet | 10.61 | 10.56 | -0.05 |
| L.Choice.NameComparison | 9.74 | 9.53 | -0.21 |
| L.Choice.OrderTable | 1.90 | 1.84 | -0.07 |
| L.Choice.StageOrderAdequacy | 3.38 | 3.27 | -0.11 |
| L.Choice.NameComparisonAdequacy | 6.20 | 6.04 | -0.17 |
| L.Choice.EarliestDisagreement | 4.17 | 4.02 | -0.15 |
| L.Hierarchy | 2.71 | 2.61 | -0.10 |
| L.Coding.CodeSet | 3.34 | 3.31 | -0.03 |
| L.Choice.InternalWellOrder | 2.82 | 2.75 | -0.07 |
| L.Coding.SatisfactionGraph | 5.92 | 5.75 | -0.17 |
| L.Coding.PinnedRecursion | 6.56 | 6.51 | -0.05 |
| L.GCH.SatisfactionDescription | 2.03 | 2.04 | +0.01 |
| **sum** | **64.71** | **63.41** | **-1.30 (-2.0 %)** |

Seconds, wall time. The within-pair spread was at most 0.07 s. Every delta is below its
module's noise floor (Q-10), but 15 of 16 have the same sign in both run orders. Peak RSS fell
in 12 of 16 modules, for example NameComparison 914 to 843 MB and InternalWellOrder 564 to
523 MB. It rose in L.Hierarchy (584 to 610 MB), HierarchySequence (389 to 396 MB) and
SatisfactionDescription (432 to 449 MB). The pilot did not regress, so the full conversion
went ahead.

### Full conversion

All 56 chapters that applied the exact instance were converted. The tree checked green on the
first attempt; a second pass then removed imports that became unused (`isL`, `isL-trans`,
`import FOL.Absoluteness`), which the `unused-import` lint reports. Cold `--profile=modules`
of the staged tree, compared with the HEAD profile:

- **Total:** 149,590 ms to 142,019 ms, -7.57 s (-5.1 %). Wall 149.78 s to 142.18 s. RSS of the
  profiled run 1,866,645,504 B to 1,686,011,904 B.
- **Diffuse gain.** The largest single gains are CodeDomainAdequacy -0.59 s,
  SatisfactionGraph -0.45 s, ConstructibleHull -0.45 s, NameComparison -0.39 s,
  SatisfactionClauseSemantics -0.32 s, HullCounting -0.30 s. About 40 modules gain between
  0.05 s and 0.3 s.
- **No regression.** The largest increase of any module is L.GCH.SkolemHull +0.06 s, which is
  inside the between-series band (Q-11). `L.Constructible` does not appear among the movers.

The two profiles are single cold runs taken about an hour apart, so the per-module deltas are
between-series figures. The paired pilot rows above are the within-series confirmation.

### The four seals

Each seal was removed on a staged scratch copy of the converted tree (`unseal.py`): the formula
became a transparent top-level definition, its read lemmas stayed in their `opaque` block, and
the `unfolding` clause named a dummy opaque constant instead. Producer and consumers were then
measured against the converted tree, two runs each, alternated.

| seal | module measured | sealed | unsealed | verdict |
|---|---|---|---|---|
| `StepAt` (HierarchySequence) | HierarchySequence, Hierarchy, OrderTable, StageOrderAdequacy, LimitStageOrder, EarliestDisagreement, InternalWellOrder (sum) | 18.22 s | 18.25 s | **neutral: removed** |
| `DefAt` (DefinablePowerSet) | InternalWellOrder | 2.71 s | 7.55 s | keep |
| | DefinablePowerSet, HierarchySequence, StageOrderAdequacy, DefinablePowerSetDescription | 18.32 s | 18.26 s | flat |
| `CodesAt` (StageOrderAdequacy) | InternalWellOrder | 2.70 s | 7.46 s | keep |
| | StageOrderAdequacy | 3.24 s | 3.23 s | flat |
| `satGraphOn` (SatisfactionGraph) | SatisfactionGraph | 5.77 s | 16.46 s | keep |
| | UniformSatisfaction | 6.29 s | 6.27 s | flat |

`DefAt`, `CodesAt` and `satGraphOn` still pay 4.8 s, 4.8 s and 10.7 s: the cost they prevent is
the evaluation of a built formula inside one statement (C-15). One spelling does not remove that
cost. `StepAt` paid only through the spelling mismatch, so with one spelling it no longer pays.

The `StepAt` seal was then removed in the source, and the measurement was repeated on the staged
source. In this version the read lemmas `StepAt-out`, `StepAt-back` and `StepAt-in` are
transparent too.

| module | sealed | unsealed (source) |
|---|---|---|
| L.Coding.HierarchySequence | 1.50 | 1.51 |
| L.Hierarchy | 2.51 | 2.50 |
| L.Choice.OrderTable | 1.78 | 1.77 |
| L.Choice.StageOrderAdequacy | 3.24 | 3.24 |
| L.Choice.LimitStageOrder | 2.55 | 2.54 |
| L.Choice.EarliestDisagreement | 3.95 | 3.96 |
| L.Choice.InternalWellOrder | 2.70 | 2.80 |
| **sum** | **18.22** | **18.31** |

InternalWellOrder moves by +0.10 s in both run orders (+3.7 %). That is below the Q-10 floor
of max(0.5 s, 5 %), so the removal counts as neutral, but it is a consistent small cost. The
removal deletes the `opaque` wrapper, the `opaque unfolding StepAt` fence, its trilingual
announcement and the opacity sentence of the definition, and dedents the three read lemmas.
If the owner prefers to keep every consistent sign, restoring the seal is a one-file revert of
`L.Coding.HierarchySequence` against this tree (the sealed version is kept in the scratch
directory as `HierarchySequence.sealed.lagda.md`).

### The remaining hot rows

`--profile=definitions` of each module, cold, dependencies warm, HEAD against the final tree:

| row | HEAD | final |
|---|---|---|
| `NameComparison.graphAt-value` | 5,014 ms | 4,926 ms |
| `DefinablePowerSet.graphAt-holds` | 5,028 ms | 4,981 ms |
| `UniformSatisfaction.exists` | 4,772 ms | 4,786 ms |
| `SatisfactionGraph.graphOn-out` | 2,078 ms | 2,068 ms |
| `SatisfactionGraph.graphOn-in` | 2,024 ms | 2,006 ms |

The rows did not shrink. Their cost is therefore not the cross-chapter spelling of `_⊨_`. It
is the evaluation of the transparent `towerAt`, `closedAt` and `tableAt` at the 14-slot
environment inside one statement (C-15). The candidate cure remains to seal those three
formulas at birth. It was not attempted in this pass. The three formulas have 6, 9 and 7
consumer chapters. PinnedRecursion and SatisfactionDescription project the satisfaction of
`tableAt` directly, and the `Δ₀-*At` certificates compute on the transparent formulas. Each of
these sites needs read lemmas or an `unfolding` block, and the cure must be measured site by
site (Q-19). That is a separate task.

### Final cold runs

Both runs are `/usr/bin/time -l make typecheck-cold` on the final tree. The HEAD control is the
same cold check on the staged HEAD snapshot (`outcrop-agda src/Origin.lagda.md`, interfaces
removed), run directly after them in the same session.

| run | Agda real | peak RSS | exit |
|---|---|---|---|
| final 1 | 143.60 s | 1,632,485,376 B | 0 (123 `Checking`) |
| final 2 | 145.01 s | 1,632,485,376 B | 0 (123 `Checking`) |
| HEAD control | 146.94 s | 1,791,016,960 B | 0 (123 `Checking`) |

Against the two HEAD figures (149.30 s and the control 146.94 s, mean 148.1 s), the final mean
of 144.3 s is 3.8 s (2.6 %) faster. The profile pair gives 7.6 s (5.1 %). Both are at or below
the Q-10 floor of max(0.5 s, 5 %), so the honest reading is: the total is not worse, and the gain
is small and diffuse, at the edge of what one run per arm can resolve. Peak RSS is +13 MB
(+0.8 %) against the make baseline and -158 MB against the control run; both are inside the
GC-phase band (H-14), so it is unchanged.

## Suggested handbook evidence

Not applied, because the handbook is outside this task's writable paths:

- **C-1.** Unifying 56 module-application spellings of one relation gave a diffuse 2.6 % to
  5 % on the whole tree. It did not move rows whose cost is evaluation inside one statement.
- **S-14 and Q-19.** After the spelling was unified, one of four seals (`StepAt`) became neutral
  (+0.09 s over seven consumers), and three still paid 4.8 s, 4.8 s and 10.7 s.

## Changes

- **Home.** `src/L/Constructible.lagda.md`: `import FOL.Absoluteness`; the new section
  "Satisfaction in the constructible universe" (en/zh/ja) with the two lines above; one sentence
  in the introduction and in the recap.
- **56 consumers.** Each lost its `module AbsL = …` (one used the name `AbsSF`) and its
  `open AbsL …` line, and gained `_⊨_` (plus `⟦_⟧` in FormulaReflection, StageOrderAdequacy,
  Coding.Model and Coding.Expressions, and `abs₀` in Absoluteness, Axioms.Separation and
  GCH.HierarchyDescription) in its `L.Constructible` import. `AbsL.abs₀` in
  HierarchyDescription became `abs₀`. Imports that became unused were removed. A fence that
  became empty was removed; its paragraph now trails the preceding block, which the style guide
  allows for follow-up remarks.
- **Prose.** Each paragraph that described a local application now says that the chapter uses
  the shared relation imported from `L.Constructible`, in all three languages. Inline Agda that
  named removed imports (`isL`, `isL-trans`, `AbsL`, `AbsSF`, `_⊨ᵐ_`,
  `FOL.Absoluteness.Single`) was reworded. In ConstructibleHull, "three aliases" became "two
  aliases". No em dashes, Japanese in plain style, no glossary entry added.
- **Seal.** `StepAt` in `L.Coding.HierarchySequence` is transparent again (see above).
- **Not converted.** `L.Definability` (`module Abs = … 𝒮ᵥ M Atrans`) and the two applications
  in `L.GCH.SkolemHull` (at `Lset α` and at `U`) use other classes and stay as they are.

No statement re-exported by `src/Origin.lagda.md` changed. No postulate, hole or `TERMINATING`
was added. `FOL.Syntax`, the catalog, the glossary and every `human_reviewed` flag are
untouched. No `-- perf:` comment was added; the rationale is in the prose of the home section
and in this report (T-15).

## Gates

| gate | exit |
|---|---|
| `make check` | 0 (91 modules rechecked through the parallel driver, 614 unit tests OK, site lint 0 errors) |
| `make milestone-lint` | 0 (122 source modules consumed by Origin) |
| `check-glossary.py --check` | 0 |
| `check-literary-exposition.py --check`, 57 changed chapters | 39 exit 0; 18 exit 1 with the same error count as HEAD |
| `lint-prose.py --check` on this report | 0 |
| `outcrop lint` (site lint) | 0 errors |

The 18 literary failures exist at HEAD with identical counts (compared against a
`git archive HEAD` export): Axioms.Separation 2, CodeSet 2, CodeShape 6, DefinablePowerSet 2,
EnvironmentAgreement 1, EnvironmentSet 5, EnvironmentTower 12, FormulaRecovery 5,
Satisfaction 2, SatisfactionBridge 9, SatisfactionClauseSemantics 13, SatisfactionGraph 7,
SlotClosure 6, SubformulaClosure 1, UniformSatisfaction 3, FormulaReflection 4, Hierarchy 1,
Recursion.Graph 2.

Limitation: the `inline-agda-scope` lint is advisory and needs fresh compiler evidence from an
HTML build. Evidence is stale for 109 of 123 chapters in this checkout, before and after the
change, and no HTML build was run. The inventory shows no unresolved new span outside
`L.Constructible`. There, the spans `AbsL`, `_⊨_`, `⟦_⟧`, `abs₀` and
`FOL.Absoluteness.Single` are unresolved only because that chapter's evidence predates the
edit; all five are declared or imported in it now.

## Files touched

57 source chapters and this report:

- `src/L/Absoluteness.lagda.md`
- `src/L/Axioms/Full.lagda.md`
- `src/L/Axioms/Power.lagda.md`
- `src/L/Axioms/Separation.lagda.md`
- `src/L/Cardinal.lagda.md`
- `src/L/Choice/EarliestDisagreement.lagda.md`
- `src/L/Choice/InternalWellOrder.lagda.md`
- `src/L/Choice/LimitStageOrder.lagda.md`
- `src/L/Choice/NameComparison.lagda.md`
- `src/L/Choice/NameComparisonAdequacy.lagda.md`
- `src/L/Choice/OrderTable.lagda.md`
- `src/L/Choice/StageOrderAdequacy.lagda.md`
- `src/L/Choice/Transversal.lagda.md`
- `src/L/Coding/Closure.lagda.md`
- `src/L/Coding/CodeDomainAdequacy.lagda.md`
- `src/L/Coding/CodeSet.lagda.md`
- `src/L/Coding/CodeShape.lagda.md`
- `src/L/Coding/DefinablePowerSet.lagda.md`
- `src/L/Coding/EnvironmentAgreement.lagda.md`
- `src/L/Coding/EnvironmentSet.lagda.md`
- `src/L/Coding/EnvironmentTower.lagda.md`
- `src/L/Coding/Expressions.lagda.md`
- `src/L/Coding/FormulaRecovery.lagda.md`
- `src/L/Coding/HierarchySequence.lagda.md`
- `src/L/Coding/Injection.lagda.md`
- `src/L/Coding/Model.lagda.md`
- `src/L/Coding/PinnedRecursion.lagda.md`
- `src/L/Coding/Quantification.lagda.md`
- `src/L/Coding/Satisfaction.lagda.md`
- `src/L/Coding/SatisfactionBridge.lagda.md`
- `src/L/Coding/SatisfactionClauseSemantics.lagda.md`
- `src/L/Coding/SatisfactionGraph.lagda.md`
- `src/L/Coding/SatisfactionGraphSet.lagda.md`
- `src/L/Coding/SlotClosure.lagda.md`
- `src/L/Coding/SubformulaClosure.lagda.md`
- `src/L/Coding/UniformSatisfaction.lagda.md`
- `src/L/Constructible.lagda.md`
- `src/L/DefinableInjection.lagda.md`
- `src/L/ExistentialReflection.lagda.md`
- `src/L/FormulaReflection.lagda.md`
- `src/L/GCH/CardinalSquareLaw.lagda.md`
- `src/L/GCH/ConstructibleHull.lagda.md`
- `src/L/GCH/DefinablePowerSetDescription.lagda.md`
- `src/L/GCH/FiniteSequenceCoding.lagda.md`
- `src/L/GCH/HierarchyDescription.lagda.md`
- `src/L/GCH/HullCounting.lagda.md`
- `src/L/GCH/LeastWitnessMap.lagda.md`
- `src/L/GCH/OmegaRecursion.lagda.md`
- `src/L/GCH/OrderType.lagda.md`
- `src/L/GCH/SatisfactionDescription.lagda.md`
- `src/L/GCH/StageCountingTools.lagda.md`
- `src/L/GCH/StageInjection.lagda.md`
- `src/L/GCH/SuccessorIntoPowerSet.lagda.md`
- `src/L/Hierarchy.lagda.md`
- `src/L/InjectionComposition.lagda.md`
- `src/L/Recursion.lagda.md`
- `src/L/Recursion/Graph.lagda.md`
- `dev/resizing/stage3/reports/shared-satisfaction.md`
