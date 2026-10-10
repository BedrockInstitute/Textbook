# Redundancy removal (2026-10-11)

Scope: reduce nonblank Agda code lines by removing pure redundancy only: duplicate
definitions, hand-built proofs that a packaged lemma provides, repeated patterns with at
least three uses, dead code and unused imports. Expository theorems, the assumption ledger
interface and layout are out of scope. Working tree: `research/resizing` at `05f9ab8d`
plus the uncommitted edits below. Handbook rule IDs refer to `dev/cubical-agda-performance.md`.

## Result

| metric | before (`05f9ab8d`) | after |
|---|---|---|
| nonblank Agda code lines (`count-agda.py`) | 27,206 | **27,128** (-78) |
| `make typecheck-cold`, real (Agda) | 145.79 s (perf-baseline report) | **144.18 s, 144.56 s** |
| peak RSS (`/usr/bin/time -l`) | 1.550 GiB | **1,707,163,648 B = 1.590 GiB** (both runs) |

- Lines: -78. The reference baseline 26,828 is not reached; what remains between the two
  figures is expository content (see the previous report) and the candidates below.
- Time: -1.2 to -1.6 s against 145.79 s, inside the noise band (Q-10: max(0.5 s, 5 %)).
- Peak RSS: +2.6 % (+43 MB), inside the 5 % band. Both runs gave the identical figure.
  Peak RSS above 1 GB is a GC-phase threshold that moves on nearly identical trees (H-14);
  no change here alters a heavy definition, so this is reported as noise, not measured
  further.

## Method

- Reference graph: compiler HTML regenerated from the warm interfaces of HEAD (in a scratch
  copy, never mixed with the site build), then a reference count per definition outside its
  own clauses and outside import lists. Every "no consumer" claim was confirmed by `grep`
  over `src/`.
- Duplicates: grouped every signature and every definition body after whitespace
  normalization and alpha-renaming of binders, plus a sliding window of repeated code
  lines. Each hit was read in context, and the import graph was checked so that the
  surviving copy is reachable without a cycle.
- Unused imports: `lint-agda.py` already enforces necessary imports, and an HTML pass found
  no unreferenced import. Only imports made unused by the changes below were removed.

## Changes

Line deltas are nonblank code lines from `count-agda.py`, per change.

| # | files | redundancy | consumer evidence | lines |
|---|---|---|---|---|
| 1 | L/Choice/EarliestDisagreement | `numS`, `numS-fst`, `memS`, `memS-fst`, `prS`, `prS-fst` were byte copies of the opaque definitions in L.Choice.LimitStageOrder, which the chapter already imports. Imported instead; dropped the now unused `numL` import. Intro prose says three of the four packages come from the limit-stage chapter. | only uses are inside EarliestDisagreement; its consumer InternalWellOrder imports only `codeOrder*` | -12 |
| 2 | L/Coding/EnvironmentSet | private `isSheafS` (iso with `g`, `sec`, `ret`) was a copy of `isSheafL` in L.Constructible, same carrier. The section "The carrier is a sheaf" is gone; the proof of `entry` cites `isSheafL`. Imports that only the copy used (`isSheaf`, `glueSheaf`, `glueSheaf-β`, `sepSheaf`, `isSheafV♯`, `nullIsL`, `isoToIsEquiv`) removed; the remaining DoubleNegationSheaf `using` list now fits one line. | one use, `entry` | -15 |
| 3 | L/Coding/Expressions (+2) and 10 chapters | `nn k = # k , numL k` was defined 11 times (EnvironmentSet, Satisfaction, CodeShape, EnvironmentAgreement, ConstructibleHull, EnvironmentTower, HullCounting, OmegaRecursion, FiniteSequenceCoding, StageCountingTools; EnvironmentTower also exported it to four chapters). Now defined once next to `numL` in L.Coding.Expressions, imported everywhere (SatisfactionGraph, PinnedRecursion, CodeDomainAdequacy, HierarchyDescription switched their import from EnvironmentTower). One spelling also serves C-1. | each local copy only used locally; all 11 chapters already imported Expressions | -21 |
| 4 | L/GCH/FiniteSequenceCoding, L/GCH/StageCountingTools | private `recPath` with implicit endpoints duplicated `recPath` of V.Hierarchy. Call sites now pass `_ _`. Unused `trunc`, `nullPath`, `rec♯` imports removed from FiniteSequenceCoding. | 4 and 3 call sites | -6 |
| 5 | L/GCH/FiniteSequenceCoding | local `i8` duplicated `i8` of L.Coding.Expressions (already imported for `i0`..`i7`); `i12` stays local. | 6 uses | -2 |
| 6 | L/Choice/NameComparison, L/Choice/CanonicalNames | `vecShift` was `≺ᵥ-subst-right` of `Naming` verbatim. `≺ᵥ-subst-right` moved out of the private block (its left twin stays private), NameComparison imports it through `NM`. | 2 uses | -4 |
| 7 | L/GCH/CardinalSquareLaw | private `↑6` was `sh6` of L.Coding.Expressions verbatim. | 6 uses | -3 |
| 8 | L/GCH/SkolemHull | local `wk` was `wkₜ` of FOL.Hyperdoctrine (+1 import line). | 9 uses | -2 |
| 9 | L/GCH/SkolemHull | opaque `isOrdAt` restated the formula `φ-ord` of L.Ordinal.Stages (already imported) and `Δ₀-isOrdAt` restated `φ-ord-Δ₀`. Now `isOrdAt = φ-ord` inside the same opaque block, `Δ₀-isOrdAt = φ-ord-Δ₀`. The seal and the `unfolding isOrdAt` readings are unchanged. | readings in `Amb`, CondensationTransfer | -2 |
| 10 | V/Hierarchy, V/Presentation, 4 importers | private `isProp∈` in V.Hierarchy duplicated `isProp∈ᵗ` of V.Presentation. One public `isProp∈ᵗ` now sits after `Mem` in V.Hierarchy; V.Presentation, V.Constructions, L.Constructible, L.Ordinal.Linear and L.Ordinal.Stages import it from there. | 14 uses | -2 |
| 11 | L/Coding/CodeAlphabet | `cd-subst` was a hand-built `J` proof of an instance of `constSubstCommSlice` (the pattern CanonicalNames already uses). | 3 uses | -1 |
| 12 | L/Choice/InternalWellOrder | `leastFst-in`, `leastSnd-in`, `leastFst-out`, `leastSnd-out` were two identical bodies stated twice at the positions `u` and `v`. Now `least-in`/`least-out` at an arbitrary position `k`, used at `u` and `v` (4 uses, stated at a variable, C-9). | 4 call sites | -4 |
| 13 | L/GCH/OrderType, L/GCH/ConstructibleHull, L/GCH/HullCounting | four proofs spelled out `rec♯ ((x ≡ y) , trunc x y) (nullPath x y)`, which is `recPath x y` of V.Hierarchy. Only the lines that held nothing but the expanded argument disappeared; the inner calls keep their line structure. | `colFo-val`, `piFo-val`, `funct`, `funct-fin` | -4 |

Total: -78.

Prose: every removed or renamed name was updated in en, zh and ja, including `{.Agda}`
spans and the sentences that introduced the removed copies. Removed sections left intros
and recaps consistent (no recap named a removed definition). No glossary or catalog entry
named any changed definition, so `site/glossary.toml` and `site/reading-catalog.json` are
unchanged. No em dashes, Japanese stays in plain style, "dense" is not used.

Safety and statements: no change touches Origin, V.Model, L.Model or L.GCH.Theorem; no
exported theorem statement changed; no postulate, hole, `TERMINATING` or new metas; every
existing `opaque`/`unfolding` boundary is unchanged (change 9 keeps the seal and replaces
only the body inside it). `FOL.Syntax` and all `human_reviewed` flags are untouched.

## Commands and exit codes

All Agda runs used `GHCRTS="-A64m -I0 -M8g"`, the repository compiler, and one Agda process
(checked with `pgrep` before each run). Raw logs are in the scratch directory `.../scratchpad/perf2/`.

| command | exit |
|---|---|
| `make typecheck LOCAL_PARALLEL=0` after each of five batches | 0, 0, 0, 0, 0 |
| `make check` (final tree) | **0** (textbook-lint 0 errors; its 67 warnings are all in untouched files) |
| `make milestone-lint` | **0**: 122 source modules consumed by Origin |
| `.venv/bin/python scripts/gate/check-glossary.py --check` | **0** |
| `check-literary-exposition.py --check` on the 29 changed chapters | 0 for 21; 1 for 8 that already fail at HEAD |
| `check-literary-exposition.py --json`, whole tree | 124 findings before and after, identical per file |
| `/usr/bin/time -l make typecheck-cold`, twice | 0, 0 (123 modules checked each) |
| `make docs-prose-gate` (this report) | 0 |

The eight chapters with pre-existing literary findings, unchanged counts: CanonicalNames 2,
CodeShape 6, EnvironmentAgreement 1, EnvironmentSet 5, EnvironmentTower 12, Satisfaction 2,
SatisfactionGraph 7, Ordinal/Linear 3 (all `fence-size`).

## Candidates rejected or needing an owner decision

| candidate | lines | reason |
|---|---|---|
| One shared `_⊨_` for L: about 50 chapters each write `module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans` and `open AbsL renaming (_⊨ᵐ_ to _⊨_)` | about -50 | Cross-tree refactor of every coding chapter and its prose; changes the spelling seen by the four seals of the previous pass (C-1, S-13, M-6). Needs a measured experiment. |
| FOL.ZFModel restates the field types of `isZFModel` in `isZF₀Model`, `ZFLift`, `isBasicModel`, `BasicLift` | about -30 | Assumption ledger interface; owner decision. `ZFLift`'s unused `zf₀` parameter is still there. |
| `Holds F x y = pr (x .fst) (y .fst) ∈ᵗ F .fst` in OrderType, OmegaRecursion and HullCounting | -1 to -4 | No common home without a new import edge or moving `Holds` into L.Recursion.Graph and re-pointing four importers of OrderType's `Holds`. |
| `ρ : Fin 2 → Fin 3` (skip the middle slot) in Recursion.Graph, ConstructibleHull (`ρf`), LeastWitnessMap, and a variant in OmegaRecursion | about -6 | Each copy is explained in its own context; a shared name needs a new export and a generalized type for OmegaRecursion. |
| FOL.Absoluteness `wk-ev` duplicates the private `ev-wk` of FOL.ZFStructure | -3 | Requires making a private lemma of a foundational FOL module public. |
| L.InjectionComposition: two `private module Sm = Small ...` and the module `OrdIncl` nothing references | -3 or more | The prose presents the private reading as carried by the module (illustration), so treated as expository. |
| V.Model `sett-out`, `which`, `back`, `ω` duplicate V.Constructions | about -9 | Deliberate: V.Model's assumption-free part must not import the Ω♯r-parameterized V.Constructions. |
| L.GCH.SatisfactionDescription `val≡`, `decode`, `tot`, `onc` versus PinnedRecursion | 0 | Same frame arguments, different bodies (different tables). Not duplicates. |
| `tri`/`≺-trans`/`col-fin` in CardinalSquareLaw, StageCountingTools, SuccessorIntoPowerSet | 0 | Same pattern on different orders; a generic helper would not be clearer. |
| `numAt` in NameComparison and NameComparisonAdequacy (equal to `nn`) | 0 | Local names with 61 uses; replacing the body by `nn` saves no line. |
| Satisfaction `cond∈-in/out` versus `cond≐-in/out` | 0 | Same body at two different atoms; a generic version needs the atom as a parameter with its unfolding. |
| Expository dead code listed in the previous report | about -600 | Out of scope by owner decision. |

## Files touched

- `src/L/Choice/CanonicalNames.lagda.md`
- `src/L/Choice/EarliestDisagreement.lagda.md`
- `src/L/Choice/InternalWellOrder.lagda.md`
- `src/L/Choice/NameComparison.lagda.md`
- `src/L/Coding/CodeAlphabet.lagda.md`
- `src/L/Coding/CodeDomainAdequacy.lagda.md`
- `src/L/Coding/CodeShape.lagda.md`
- `src/L/Coding/EnvironmentAgreement.lagda.md`
- `src/L/Coding/EnvironmentSet.lagda.md`
- `src/L/Coding/EnvironmentTower.lagda.md`
- `src/L/Coding/Expressions.lagda.md`
- `src/L/Coding/PinnedRecursion.lagda.md`
- `src/L/Coding/Satisfaction.lagda.md`
- `src/L/Coding/SatisfactionGraph.lagda.md`
- `src/L/Constructible.lagda.md`
- `src/L/GCH/CardinalSquareLaw.lagda.md`
- `src/L/GCH/ConstructibleHull.lagda.md`
- `src/L/GCH/FiniteSequenceCoding.lagda.md`
- `src/L/GCH/HierarchyDescription.lagda.md`
- `src/L/GCH/HullCounting.lagda.md`
- `src/L/GCH/OmegaRecursion.lagda.md`
- `src/L/GCH/OrderType.lagda.md`
- `src/L/GCH/SkolemHull.lagda.md`
- `src/L/GCH/StageCountingTools.lagda.md`
- `src/L/Ordinal/Linear.lagda.md`
- `src/L/Ordinal/Stages.lagda.md`
- `src/V/Constructions.lagda.md`
- `src/V/Hierarchy.lagda.md`
- `src/V/Presentation.lagda.md`
- `dev/resizing/stage3/reports/redundancy.md` (this report)

Not touched: `site/glossary.toml`, `site/reading-catalog.json`, `src/FOL/Syntax.lagda.md`,
`outcrop/`, `scripts/`, README, docs, AGENTS.md, the Makefile.
