# Performance and size against the README baseline (2026-10-10)

Scope: bring the three README metrics recorded at `ee113da3` (2026-10-08) back below
that baseline through genuine code changes. Working tree: `research/resizing` at
`a8c23621` plus the uncommitted edits listed below. Handbook rule IDs refer to
`dev/cubical-agda-performance.md`.

## Result

| metric | README (`ee113da3`, 2026-10-08) | `ee113da3` re-measured today | HEAD `a8c23621` today | after (this change) |
|---|---|---|---|---|
| nonblank Agda code lines (`count-agda.py`) | 26,828 | 26,828 | 27,328 | **27,206** |
| `make typecheck-cold`, real | 191.59 s | 194.76 s (1 run, direct wrap) | 194.67 / 194.59 s | **146.91 / 147.10 s** |
| peak RSS (`/usr/bin/time -l`) | 1,651,261,440 B = 1.538 GiB | 1,667,006,464 B = 1.553 GiB | 1,645,101,056 B = 1.532 GiB (max of 2) | **1,663,909,888 B = 1.550 GiB** (both runs) |
| instructions retired (agda wrapped directly) | n/a | 2.811e12 | 2.852e12 (profiled run) | 2.135e12–2.150e12 |

Verdict, honestly stated:

- **Time: beaten beyond noise.** −47.7 s (−24.5 %) against the same-day baseline commit,
  −44.6 s (−23.3 %) against the README figure. The noise threshold is max(0.5 s, 5 %) ≈ 10 s
  (Q-10). Instructions fall by 24 %, so the gain is not machine drift (Q-14).
- **Lines: not beaten.** −122 against HEAD; still +378 against 26,828. Reaching the baseline
  would require deleting expository theorems that nothing consumes. Those deletions are owner
  decisions, listed below.
- **Peak RSS: unchanged within noise. It is neither a beat nor a regression.** The final tree
  is 0.8 % above the README figure and 0.2 % below the same-day baseline commit. Peak RSS above
  1 GB is a GC-phase threshold that is chaotic across nearly identical trees (H-14).
  - Seals only: 1.641 GB.
  - Seals plus the GCH/FOL deletions: 1.634 GB.
  - Seals plus the non-Coding deletions: 1.815 GB.
  - Final tree: 1.664 GB.

  GHC `-s` statistics give a steadier picture. Maximum residency was 681 MB for `ee113da3`,
  682 MB for HEAD and 701 MB for the final tree. The final tree had 57 major-GC samples against
  87–88, so the residency figure is coarser. Heap allocation fell from 917–926 GB to 658 GB.

The README baseline time (191.59 s) and the later 197.05 s (d6b6ff2b) were single runs on
different days. Today the baseline commit and HEAD measure the same: 194.76 s against
194.6–194.7 s. The apparent +5.5 s between them was therefore machine drift (Q-14), not a
code regression.

## Commands and exit codes

All Agda runs used `GHCRTS="-A64m -I0 -M8g"` and the repository compiler. Each run was the only
Agda process on the machine (checked with `pgrep`; mediaanalysisd and other desktop load gave
load averages of 3.5–6.9, recorded in each run's metadata). Raw logs are in the scratch directory
`…/scratchpad/perf/`.

| run | command | exit |
|---|---|---|
| HEAD cold ×2 | `/usr/bin/time -l make typecheck-cold` | 0, 0 (123 `Checking`) |
| HEAD profile | `outcrop-agda --profile=modules src/Origin.lagda.md`, staged HEAD snapshot, cold | 0 (195.86 s) |
| baseline profile | same, on a staged `git archive ee113da3` snapshot | 0 (193.29 s, 122 modules) |
| baseline plain | direct `/usr/bin/time -l outcrop-agda src/Origin.lagda.md`, cold | 0 (194.76 s) |
| after cold ×2 | `/usr/bin/time -l make typecheck-cold` | 0, 0 (146.91 s, 147.10 s) |
| after profile | `--profile=modules`, cold | 0 (146.64 s) |
| `-s` statistics | `GHCRTS="-A64m -I0 -M8g -s"`, cold, baseline/HEAD/final | 0, 0, 0 |
| `make check` | final tree | **0** |
| `make milestone-lint` | final tree | **0**: 122 source modules consumed by Origin |
| `check-glossary.py --check` | | **0** |
| `check-literary-exposition.py --check` | each of the 24 changed chapters | 0 for 17. 1 for 7, with the same findings as HEAD (see below) |
| `count-agda.py` | before/after | 27,328 → 27,206 |

The seven literary failures already fail at HEAD, with the same finding counts. These are
pre-existing `fence-size` and `preceding-exposition` findings in StageOrders (2),
CodeDomain (1), CodeShape (6), DefinablePowerSet (2), EnvironmentSet (5),
SatisfactionClauseSemantics (13) and SatisfactionGraph (7). No change added a finding, and
several fence counts fell. Fixing them would mean re-splitting long proofs into more fences
with new prose, which is outside this task.

Protocol deviations:

- **Parallel `make typecheck`.** The first incremental `make typecheck` ran with the Makefile
  default `LOCAL_PARALLEL=1`, so two Agda processes ran for about 2.5 minutes. That is within
  the machine cap of 2, but against the brief's one-process rule. A request to stop it was
  refused by the sandbox, so it ran to completion. Later checks used `LOCAL_PARALLEL=0`.
- **`make check`.** It runs its own typecheck through the parallel driver (`AGDA_JOBS=2`),
  so its typecheck stage also used two processes.

## Where the growth and the slowdown came from (`ee113da3` → HEAD)

Lines (+500, same tool for both):

- **Growth.** Almost all of it is new mathematics of the atomic restructure:
  - V/Hierarchy +211: small identity type `~`, `locallySmall`, `∈-small`, `separate₀`;
  - Base/ResizedLEM +189, Base/InternalLEM +165 and Base/Resizing +127: new chapters;
  - V/Model +187: the ledger and the presentation theorem;
  - FOL/ZFModel +87: the `ZFLift`/`assemble` ledger records;
  - L/Hierarchy +78;
  - L/Choice/FiniteStageOrders +59;
  - Base/DoubleNegationSheaf +46: the two-level connectives.
- **Shrinkage:**
  - L/Choice/OrderTable −246;
  - Base/InternalClassical −77 and Base/Impredicativity −24 (removed);
  - about 40 L modules −1 to −36 each.

Time (per-module profile, cold, same session):

| | total |
|---|---|
| `ee113da3` | 193.16 s |
| HEAD | 195.75 s |

The +2.6 s (+1.3 %) is noise-level and diffuse:

- **Gains.** L.Hierarchy −3.7 s (the sealed `tableBuild`) and L.Choice.OrderTable −0.85 s.
- **Additions:**
  - new Base chapters +0.5 s;
  - V.Model +0.41 s and V.Hierarchy +0.32 s (new content);
  - L.Model +0.26 s.
- **Uniform drift.** Most heavy L modules moved by +2 % to +7 %: InternalWellOrder +0.7 s,
  SatisfactionGraph +0.4 s, NameComparison, SatisfactionClauseSemantics, PinnedRecursion,
  CardinalSquareLaw and EarliestDisagreement each about +0.3 s. That is inside the
  between-series band (Q-11). No single module regressed by a measurable mechanism.

Concentration at HEAD:

| module | cold time | share of the tree |
|---|---|---|
| L.Choice.InternalWellOrder | 38.5 s | 20 % |
| L.Coding.SatisfactionGraph | 16.0 s | 8 % |

Both existed at the baseline with the same cost, and both were consumer-side spelling problems
(below).

### The `open Connectives {ℓ}` lead (I-4)

`Connectives` went from `{ℓ}` to `{ℓ₀ ℓ}` in the atomic restructure. The second level now
appears only inside `ℓ-max ℓ₀ ℓ`, the I-4 shape. It was measured at the heaviest site that
opens it, L.Coding.DefinablePowerSet: module cold, dependencies warm, alternating arms, first
run discarded (Q-11, Q-12).

| arm | runs |
|---|---|
| unpinned | 10.68, 10.82 s |
| pinned `{ℓ} {ℓ-suc ℓ}` | 10.52, 11.09, 10.94 s |

No measurable effect (Q-10). The pinned arm's RSS was 13 MB lower. The pin was not applied
tree-wide, because no mechanism was measured (X-15, Q-19). This is a negative result for the
lead.

## Changes made

### Seals: the time lever (S-1, S-3, C-1, C-15; measured per Q-1, Q-5, Q-19, Q-20)

The definitions profile of L.Choice.InternalWellOrder (cold, dependencies warm, 39.3 s total)
put 36.7 s in four rows of `Reading.Pack`:

| row | time | what it checks |
|---|---|---|
| `packAll` | 17.0 s | the packed tuple |
| `hg` | 14.6 s | `Lset-defines …`, a one-line application |
| `hcs` | 2.6 s | `CodesAt-in …` |
| `hdef` | 2.5 s | `DefAt-stage …` |

**Mechanism.** Each row states, at a concrete environment, the satisfaction of a large
transparent formula (`LsetGraphAt` = `GraphAt StepAt`, then `DefAt`, then `CodesAt`) that its
producer delivers under a different spelling. Each module has its own module-application
copies of `AbsL._⊨ᵐ_` and of the imported formula names. The conversion then evaluates the
satisfaction of the whole built formula (C-1, C-15). The precedent `RelStepAt` in
EarliestDisagreement already seals such a formula at birth.

**Cure.** Each formula became `opaque` where it is born. Only its own read lemmas unfold it,
in an `opaque unfolding X` block, so a type that mentions the formula is an atom for every
consumer.

| chapter | sealed formula | read lemmas inside `unfolding` | effect (measured) |
|---|---|---|---|
| L.Coding.HierarchySequence | `StepAt` | `StepAt-out`, `StepAt-back`, `StepAt-in` | InternalWellOrder 38.5 → 10.9 s (`hg` 14.6 s → 36 ms); HierarchySequence and L.Hierarchy unchanged (≈0.28 s, ≈1.3 s) |
| L.Coding.DefinablePowerSet | `DefAt` | `DefAt-in`, `DefAt-out` | InternalWellOrder 10.9 → 6.0 s; DefinablePowerSet 9.5 → 9.2 s (flat) |
| L.Choice.StageOrderAdequacy | `CodesAt` | `CodesAt-out`, `CodesAt-in` | InternalWellOrder 6.0 → 1.2 s; StageOrderAdequacy 1.85 → 1.89 s (flat) |
| L.Coding.SatisfactionGraph | `satGraphOn` (private) | `graphOn-in`, `graphOn-out` | SatisfactionGraph 16.3 → 5.0–5.7 s: `graph-in` and `graph-out` 5.3 s each → below the profile threshold |

Each seal was first built and measured on a staged scratch copy of HEAD. The source edit was
then checked to stage to the same bytes. The final per-module profile against HEAD shows no
consumer moving by more than +0.1 s (Q-20, Q-27).

| module | HEAD | final |
|---|---|---|
| L.Choice.InternalWellOrder | 38.55 s | 1.22 s |
| L.Coding.SatisfactionGraph | 16.03 s | 5.00 s |
| Total | 195.75 s | 146.55 s |

Each seal adds trilingual prose:

- one sentence at the definition saying it is opaque and that only the readings below unfold it;
- one short group before the `unfolding` fence, following the RelStepAt precedent (T-15).

The seals add 12 code lines.

### Dead code removed (M-14; every consumer checked by grep across `src/`)

Dead code was found from the compiler's HTML anchors with a reachability pass from Origin, then
confirmed by grep. Lines are nonblank code lines, from `count-agda.py`.

**Unused sections and definitions**

| file | removed | lines |
|---|---|---|
| L/DefinableInjection | Section "Reading injection codes as formulas": `injCodeAt`, `InjCodeAt.read/fill`, `injLAt`, `InjLAt.read/fill`, `cardinalAt`. Nothing imports any of them. Also the imports they alone used (`L.Coding.Model` lemmas, connectives). The section heading was renamed "From a rule to a set of pairs" in all three languages. The intro and recap were updated. | −42 |
| L/Recursion | Section "Starting from a function of the metatheory": record `Definition`, `asRecursion`, module `Image`, and `table`, which only re-exported. No consumer. L.DefinableInjection builds its own recursion. Intro and recap updated. | −21 |
| L/Coding/Closure | `oneSameAt`, `unSameClosed-out`, `unSameClosed-in`. The prose itself said no clause uses them. Construction prose updated. | −21 |
| L/Choice/FiniteStageOrders | `isPropIsFirstStage`, `IsFirstStageₚ` (TASKS §6 "IsLevelₚ"), and the unused module application `module WP = Sheafified (Below k) ℓ` (M-6) | −6 |
| FOL/Coding | Section "The coding relation": data types `CodesT` and `Codes`, which have no consumer | −5 |
| L/WellOrder/Base | `leastOfFormula` and the two imports used only by it | −7 |
| FOL/LevyHierarchy | `δ-¬`, `δ-⊤` and the imports `¬̇_`, `⊤̇`. No consumer. The paragraph keeps its explanation of why negation and truth need no constructor. | −4 |
| L/Coding/Expressions | `tagPairAtL` | −4 |
| L/Coding/CodeShape | `UnSame`, which the prose called unused | −2 |
| L/GCH/OrderType | `isPropMem` | −2 |
| L/GCH/SkolemHull | `β-spec` | −2 |

**Duplicate**

| file | change | lines |
|---|---|---|
| L/GCH/ConstructibleHull | `ω-num` was a byte duplicate of the private `decode-num`. Its one use now calls `decode-num`. The subsection "Numerals and vectors" became "Vectors" in all three languages. The re-export of `Iterate`'s own `ω-num`/`Num` is kept, because L.GCH.HullCounting uses it through `Telescope.HullIter.It`. | −3 |

**Unused aliases, module applications and imports** (M-6, M-8)

| file | removed | lines |
|---|---|---|
| L/Coding/Quantification | alias `E` and the `import L.Coding.Expressions … as CodingExpressions` it alone used | −2 |
| L/Coding/SatisfactionClauseSemantics | alias `E` and its import | −2 |
| L/Coding/PinnedRecursion | the unused `open Connectives {ℓ}` (TASKS §6) | −1 |
| L/Choice/StageOrders | the unused `module WS = Sheafified (λ u v → …) ℓ` | −1 |
| L/Coding/CodeDomain | `module AbsL = …` application; imports `FOL.Absoluteness`, `𝒮ᵥ`, `isL`, `isL-trans` | −3 |
| L/Coding/EnvironmentSet | `module ModelL = FOL.ZFModel 𝒮ʟ`; `import FOL.ZFModel` | −2 |
| L/CardinalAbove | `module SV = ZFStructure 𝒮ᵥ` | −1 |
| L/GCH/Assembly | `module SV = ZFStructure 𝒮ᵥ` | −1 |
| L/GCH/ConstructibleHull | `module SemV = …`; `import FOL.Semantics` (part of this file's −5) | |

Prose was kept accurate in all three languages: every removed `{.Agda}` mention and every
"four aliases" count was adjusted. No glossary or catalog entry referred to the removed names.
No em dashes were added, Japanese stays in plain style, and "dense"/稠密 is not used.

Time effect of the deletions: within noise. Compare HEAD plus the seals alone (147.83 s) with
the final tree (146.91 / 147.10 s).

### Statements and safety

- No change touches Origin, V.Model, L.Model or L.GCH.Theorem. No exported statement changed.
- No postulates, holes or `TERMINATING`.
- The assumption gate passes within `make check`.
- `FOL.Syntax` (human-reviewed) is untouched, and no `human_reviewed` flag changed.

## Candidates not applied

**Lines.** The expository content that nothing consumes is what stands between 27,206 and
26,828. Removing it is an owner decision, because these are theorems stated for the reader.
Lines come from the reachability pass:

| content | lines | note |
|---|---|---|
| Base.ResizedLEM | about 157 | the resizing-map equivalences `LEM↔isEquivBit`, `WLEM↔…`, `LEM→Ω♭Resizing`, … |
| V.CantorBernstein | about 95 | `cantor-bernstein`, `mutual→bijection`, `∃bijection` |
| Base.InternalLEM | about 92 | `excluded-middle₀`, `Bool♯≃Ω♯` and its iso |
| Base.Resizing | about 85 | `split`, `irrefutableOuter`, `hProp≃ΣΩ♭`, the `↔isEquiv…` lemmas |
| FOL.Hyperdoctrine | about 63 | `Def` module, `∧-comm`/`∧-mono`/…, `Elementary` |
| V.Model | about 59 | `TwoElement` and `presentation` |
| L.Axioms.Separation | about 19 | `replaceΔ₀`, `ReplImage` |
| FOL.Absoluteness | about 15 | `σ₁-up`, `π₁-down` |
| FOL.ZFModel | about 12 | `∅`, `pair-spec`, `⋃`, `ω` |
| L.CantorBernstein | about 10 | |
| FOL.Manipulation.Relabelling | about 10 | `mapΣₙ`, `mapΠₙ` |
| Base.SheafAccessibility | about 9 | `no-descent` |
| FOL.Semantics | about 4 | `FormulaPredicate`; its last would-be consumer was removed |
| L.Coding | about 8 | the `Δ₀-*At` certificates `Δ₀-codesAt`, `Δ₀-towerAt`, `Δ₀-prAtL`, `Δ₀-tableAt`; prose claims rest on them |

**Time:**

- **Remaining hot rows** in the final definitions profile (131 s profiled):

  | row | time |
  |---|---|
  | `NameComparison.graphAt-value` | 5.4 s |
  | `DefinablePowerSet.graphAt-holds` | 5.0 s |
  | `UniformSatisfaction.exists` | 4.9 s |
  | `SatisfactionGraph.graphOn-in/out` | 2.0 s each |

  They have the same shape: a `GraphWitOn` witness whose components restate `⊨ towerAt`,
  `⊨ closedAt` and `⊨ tableAt` at the 14-slot environment. Sealing `towerAt`
  (EnvironmentTower), `closedAt` (Closure) and `tableAt` (SatisfactionClauses) at birth is the
  same cure. It is not applied here, because PinnedRecursion and SatisfactionDescription
  destructure `⟨ γ ⊨ tableAt … ⟩♯` directly, and the unused `Δ₀-*At` certificates compute on
  the transparent formulas. Both need `unfolding` blocks at those sites, and the cure must be
  measured site by site (Q-19).
- **One shared `_⊨_`.** A single shared instance of `FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans`,
  in place of one `module AbsL = …` per chapter, would remove the spelling mismatch at its
  source (C-1). It is a cross-tree refactor and was not measured.

**Owner decisions:**

- `record ZFLift` takes `zf₀` and never uses it (TASKS §6). Removing it changes the ledger
  interface, which the owner designed.
- `isProp∈` (V.Hierarchy, private) duplicates `isProp∈ᵗ` (V.Presentation). Deduplicating it
  touches the most-imported V chapter for −2 lines.

**Peak RSS.** No lever was found that moves it beyond the GC-phase band. Max residency is about
680–700 MB for every tree.

## Files touched

- `src/FOL/Coding.lagda.md`
- `src/FOL/LevyHierarchy.lagda.md`
- `src/L/CardinalAbove.lagda.md`
- `src/L/Choice/FiniteStageOrders.lagda.md`
- `src/L/Choice/StageOrderAdequacy.lagda.md`
- `src/L/Choice/StageOrders.lagda.md`
- `src/L/Coding/Closure.lagda.md`
- `src/L/Coding/CodeDomain.lagda.md`
- `src/L/Coding/CodeShape.lagda.md`
- `src/L/Coding/DefinablePowerSet.lagda.md`
- `src/L/Coding/EnvironmentSet.lagda.md`
- `src/L/Coding/Expressions.lagda.md`
- `src/L/Coding/HierarchySequence.lagda.md`
- `src/L/Coding/PinnedRecursion.lagda.md`
- `src/L/Coding/Quantification.lagda.md`
- `src/L/Coding/SatisfactionClauseSemantics.lagda.md`
- `src/L/Coding/SatisfactionGraph.lagda.md`
- `src/L/DefinableInjection.lagda.md`
- `src/L/GCH/Assembly.lagda.md`
- `src/L/GCH/ConstructibleHull.lagda.md`
- `src/L/GCH/OrderType.lagda.md`
- `src/L/GCH/SkolemHull.lagda.md`
- `src/L/Recursion.lagda.md`
- `src/L/WellOrder/Base.lagda.md`
- `dev/resizing/stage3/reports/perf-baseline.md` (this report)

Not touched: `site/glossary.toml`, `site/reading-catalog.json`, `scripts/tests/*`, `outcrop/`,
README, docs, AGENTS.md, the Makefile.
