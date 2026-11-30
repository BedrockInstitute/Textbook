# E1: a single stable reading for L (assessment)

Date: 2026-10-13. Worktree `.worktrees/resizing`, branch `research/resizing`. Studied on a code snapshot of
`src/` taken at 607638e7 (its `src/` is identical to 78154113, the commit named in the brief; the two later
commits touched only `TASKS.md`). The concurrent wave R1 committed 5cfd1266 (restoring `Ω♯⁺`, `Ω♯⁺≡`,
`inD⁺`) while this study ran; it changes no code line count and no elimination site (inventory rerun on
5cfd1266: identical except the `Ω♯⁺` column, 99 → 161 occurrences). Nothing under `src/`, `site/`, `docs/`
or `scripts/` was edited; all scripts, logs and the pilot trees are under `_build/e1/` (index:
`_build/e1/README.txt`). Agda: one process from this study at a time, only on the staged pilot trees,
`GHCRTS="-A64m -I0 -M8g"`; every timed run recorded the number of other Agda processes (zero in every kept run).

## 0. Answers in brief

- **B1 is feasible without assumption creep.** No chapter has to start taking `ds`, and no ledger row
  changes: the construction of L and `L⊨Basic` stay at `Ω♯r`, everything else stays at `ds` and `Ω♯r`.
  Of about 78 eliminations of semantic existentials in the 63 chapters that take `Ω♯r` or nothing, 60 land
  in a stable goal (class b) and 18 are bounded by a presented set (class a); none needs `ds` (class c).
  The pilot converted six chapters (two of them the requested ones) and confirmed this in code.
- **B1 costs churn, not mathematics.** 85 chapters are touched in substance (22,237 code lines, 111 s of
  the 123 s module profile), 20 more by a one-line import change. Estimated net code lines +450
  (about +1.6 %; range −400 to +2,000), cold time +3 to +9 s (+2 to +7 %), in six waves.
- **B1 does not close M7b's gap; it probably widens it** from +5.7 s to roughly +9 to +15 s against the
  2026-10-11 control. The two-reading machinery that B1 deletes accounts for about 1 to 2 s; the rest of
  the gap is elsewhere.
- **B2 is not recommended.** Moving `isL`, `Lset-out`, the trichotomies and the other construction-level
  existentials of L to `¬¬` contradicts the design rule (guide §6), rewrites all 978 elimination sites in L,
  and makes `L.Choice.StageOrders` and the `L⊨Basic` chapter need `ds` or a restructuring.
- **Recommendation: B1, if the owner wants one reading for the exposition, and then before M8**, so that
  `research/forcing` migrates once. If the aim is fewer lines or faster checking, keep A: B1 buys neither.

## 1. The targets

Fixed in both variants: the truth values of every model are `Ω♯ (ℓ-suc ℓ)` read by `stableTruth`
(`∧ ⇒ ∀ ¬` the type formers, `∨ ∃` as `¬¬♯`); the stable structures `V.Description.Stable.𝒮ᵥ` and
`L.Constructible.Stable.𝒮ʟ` (opaque atoms) become the only structures; satisfaction `_⊨_`, the definable
subsets `DefOf`, the Skolem hulls and the internal notions (`InjL`, `IsCardinalL`, `SuccCardL`,
`isNumeralL`, `ReplImage`, the images of replacement, the `-out` lemmas of the coding layer) are stated
in the stable reading.

- **B1.** `∥_∥♯[ ℓ ]` stays as a construction-level type former where a construction gives strong existence
  for free: the membership of `V♯` and its characterizations (`pair→`, `⋃→`, `ω→`, `presented`), `isL`,
  `Lset-out`, `𝒟ₒ-intro`/`𝒟ₒ-inv`, finite choice, trichotomies of ordinals and names, least elements of
  finite stages, `∥ SetOf Q ∥♯` produced from a stage, the accessibility predicates `Acc♯`. Such facts enter
  semantic statements through `∥∥♯→¬¬` or by stability of the goal. The raw membership type `_∈ᵗ_` of
  `V♯` is exported by `V.Hierarchy` (today it is taken from `TruthView 𝒮ᵥ (sheafTruth V♯)`).
- **B2.** In addition, L contains no `∥_∥♯[ ℓ ]` at all: `isL x = ¬¬♯ (Σ α. IsOrd α × x ∈ Lset α)`, stage
  and definability witnesses, trichotomies and finite choices in L are `¬¬`, and L consumes the membership
  facts of V only through `stable∈` and bounded conversions.

What disappears:

| Piece | B1 | B2 |
| --- | --- | --- |
| `sheafTruth`, `sheafExtracts` (`FOL.ZFStructure`) | deleted | deleted |
| two-level `Connectives` | one level; `∨̃ ∃̃` become `¬¬♯` forms (TASKS 21.1 step 2) | same |
| `Agree`, `Uniform`, `sheafUniform` (and `stableUniform`, the `uniform` parameter of `FOL.Absoluteness.Single`) | deleted: one truth family, agreement is the identity | same |
| `Pullback`'s generality (two `TruthValues`, an `agree` proof, the six `*-agree` paths) | reduced to one family; `Pullback` itself (two carriers) stays for absoluteness | same |
| `agree`, `agreeΔ₀`, `sameValue`, `transferSetOf`, `extensionalSt`, `foundationSt` (`L.Model`) | deleted; `L⊨Basic` and `liftL` read the axiom chapters directly | same |
| `V.Model.SheafReading` (`Δ₀-small`, `agreeΔ₀` through the sheaf reading) | replaced by a direct stable `Δ₀-small` | same |
| the two structures of `L.Constructible` (`𝒮ʟ`, `Stable.𝒮ʟ`) and the two `AbsL` | one of each | same |
| `stable⊨`, `stable∨` (`L.ExistentialReflection`), `stableInjCode`, `stableInjL`, `stableHoldsAt` | deleted: stability holds by construction | same |
| `stable∃L`, `describeLeastOrd`, `extractsL` | stay: they are the `ds` tools for data from `¬¬` over L | same, used more |
| `FOL.Manipulation.*`, `FOL.Coding` (typed at `hProp♯ ℓ (ℓ-suc ℓ)` and `sheafTruth`) | retyped to `Ω♯ (ℓ-suc ℓ)` and `stableTruth` | same |
| `isL`, `Lset-out`, `𝒟ₒ-inv`, `∥ Tri … ∥♯`, `finChoice`, `Acc♯` in L | stay | converted to `¬¬` |

The type `hProp♯ ℓ (ℓ-suc ℓ)` (`Ω♯⁺ ℓ` after R1) survives in B1 as the type of construction-level null
propositions (membership of `V♯`, `PathΩ`, `isL`, the targets of `recΩ`); it stops being a type of truth
values.

## 2. Inventory

Script `_build/e1/inventory.py` (code lines inside Agda fences, import statements excluded), outputs
`_build/e1/inv/inventory.tsv` (one row per chapter, with its parameters), `inv/totals.txt`, `inv/sites.tsv`
(every elimination site). Columns `𝒮ᵥ(sheaf)` and `𝒮ʟ(sheaf)` count the unqualified structure names;
`Ω♯⁺` counts `Ω♯⁺` and the written-out `hProp♯ ℓ (ℓ-suc ℓ)`.

| Group (parameters) | Chapters | Code lines | `sheafTruth` | `∥_∥♯[` | `∃̃` | `∨̃` | `rec♯` | `bind♯` | `map♯` | `extract` | `recΩ` | `Ω♯⁺` | `𝒮ᵥ` | `𝒮ʟ` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| FOL (none) | 15 | 1,633 | 8 | 0 | 9 | 5 | 2 | 0 | 0 | 1 | 0 | 7 | 0 | 0 |
| V (none) | 3 | 727 | 4 | 26 | 2 | 1 | 14 | 2 | 11 | 0 | 1 | 4 | 7 | 0 |
| V (`Ω♯r`) | 5 | 587 | 4 | 18 | 0 | 0 | 13 | 1 | 12 | 1 | 1 | 0 | 5 | 0 |
| L (none) | 2 | 271 | 3 | 11 | 0 | 0 | 5 | 0 | 8 | 2 | 0 | 9 | 2 | 2 |
| L (`Ω♯r`) | 38 | 6,670 | 57 | 202 | 11 | 5 | 100 | 47 | 84 | 4 | 25 | 37 | 74 | 34 |
| L (`ds`, `Ω♯r`) | 54 | 16,745 | 63 | 388 | 12 | 8 | 181 | 147 | 206 | 10 | 159 | 42 | 57 | 69 |
| **Total** | 117 | 26,633 | 139 | 645 | 34 | 19 | 315 | 197 | 321 | 18 | 186 | 99 | 145 | 105 |

Elimination sites by target (`_build/e1/classify.py`, syntactic, `inv/sites-classified.tsv`): 1,037 sites,
of which 554 build another `∥ ∥♯` (`bind♯`, `map♯`), 352 land in a goal that is stable for free
(membership 221, equality 62, satisfaction 41, falsity 22, ordinals 6), 34 in a non-stable goal (data 19,
`Acc♯` 10, `isL` 3, `hasSize` 2) and 97 in a goal passed as a parameter. Only the eliminations of
**semantic** existentials matter for B1; most of the 1,037 eliminate construction-level facts and stay.

Chapter classes for B1 (`_build/e1/tools/touch.py`, `inv/touch.tsv`; "semantic" means it mentions
satisfaction, `sheafTruth` other than for `_∈ᵗ_`, the sheaf connectives or `recΩ`):

| Class | Chapters | Code lines | Module profile (M4 cold run) |
| --- | --- | --- | --- |
| semantic | 85 (49 `ds`, 24 `Ω♯r`, 12 none) | 22,237 | 111.3 s |
| mechanical (one import line) | 20 | 3,145 | 6.9 s |
| untouched | 12 | 1,251 | 2.3 s |

## 3. Assumption creep

The hand classification of every semantic elimination in the chapters that take `Ω♯r` or nothing is in
`_build/e1/inv/creep-sites.tsv`. Classes: (a) bounded over a presented set, convertible with no
assumption or with `Ω♯r`; (b) the goal is stable, convertible free; (c) needs `ds`.

| Chapter (parameters) | Sites | Class | How |
| --- | --- | --- | --- |
| `L.Axioms.Basic` (`Ω♯r`) | 6 | 2 a, 4 b | `Hits` over `Fin n` made `¬¬`; union and pair specifications into membership by `stable∈` (pilot) |
| `L.Axioms.Infinity`, `Numerals`, `Separation` (`Ω♯r`) | 5 | b | goals are memberships or other stable truth values |
| `L.CantorBernstein` (`Ω♯r`) | 2 | b | result becomes `¬¬ Bijection`; no consumer in the book |
| `L.Choice.CanonicalNames` (`Ω♯r`) | 1 | b | target is satisfaction |
| `L.Coding.Closure`, `Expressions`, `SubformulaClosure` (`Ω♯r`) | 7 | b | memberships, `V♯` equalities, satisfaction |
| `L.Coding.CodeShape` (`Ω♯r`) | 12 | b | the `-out` lemmas return `¬¬` witnesses; their consumers land in memberships, codes or `ds` chapters |
| `L.Coding.Environment` (`Ω♯r`) | 16 | b | pilot: every site converted, no assumption |
| `L.Coding.Model`, `Quantification` (`Ω♯r`) | 11 | b | as `CodeShape` |
| `L.Coding.FormulaRecovery` (`Ω♯r`) | 8 | a | the goal `Coded` (a formula of a small type with a given code) has a small copy, hence is stable |
| `L.Coding.Injection` (`Ω♯r`) | 1 | a | `toVal` extracts the value of a coded function: the value is bounded by `⋃⋃F`; one bounding lemma with `Ω♯r` (or `ds`, since all consumers take `ds`) |
| `L.Definability` (`Ω♯r`) | 2 | a | small copies of the stable reading over a presented set (pilot; simpler than today) |
| `L.GCH.SkolemHull` (`Ω♯r`) | 7 | 5 a, 2 b | Skolem witnesses over a set structure: `TermAlgebra` already takes `small₀` and a presentation |
| `V.Model`, `L.Model`, `FOL.ZFStructure` (none) | | deleted | the bridge itself |
| all other `Ω♯r` chapters (`L.Constructible`, `L.Ordinal*`, `L.Stage`, `L.Choice.{StageOrders, FiniteStageOrders, FirstIntersectionStage}`, `V.*`) | | none | construction-level eliminations only |

Totals: 78 sites, 18 (a), 60 (b), 0 (c).

**Chapters that would have to start taking `ds`: none.** Optional: `L.Coding.Injection` may take `ds`
instead of the bounding lemma. **Ledger: unchanged.** The construction of L stays `Ω♯r`
(`L.Constructible` and `L.Definability` were converted in the pilot with `Ω♯r` only); `L⊨Basic` stays `Ω♯r`
(its chapter `L.Axioms.Basic` was converted with `Ω♯r` only; `Infinity`, `Numerals`, `Separation` have only
class b sites); separation, replacement, power set, choice and GCH stay `ds`.

In the chapters that already take `ds` the picture shifts but no parameter moves. Uses of `ds` that only
proved stability of the sheaf reading (`stable⊨` in `FormulaReflection.reflect∀.bwd`, `stableInjL`,
`stableInjCode`, `stableHoldsAt`, the stabilities of `Good` in `LeastWitnessMap`, `CardinalRepresentative`,
`Assembly`) become free; the small copies of those predicates still need `sr`, and the extractions of
unique values from existentials over L (`extract isSheafL` today, free because the existential is a sheaf
one; about 10 sites in `L.Recursion`, `L.Hierarchy`, `L.Coding.EnvironmentSet`, `L.GCH.CardinalSquareLaw`,
`HullCounting`, `SuccessorIntoPowerSet`, `StageInjection`) become calls of `stable∃L` or `extractsL` with
`ds`. Eliminations into `Acc♯` in `L.Choice.InternalWellOrder` and `StageOrderAdequacy` need the same tools;
both chapters take `ds`.

**B2** adds class (c) sites where `isL` or a stage witness feeds data: `L.Choice.StageOrders.birth` (least
stage as data from an `isL` proof; would need `describeLeastOrd`, so the chapter takes `ds`), and
`L.Axioms.Basic` (`isL-directed`, `build`: a `SetOf` as data from a `¬¬` stage; needs `ds`, or a
restructuring that realizes the sets in `V♯` and proves `isL` as a `¬¬` proposition). The `L⊨Basic` row
would then read `ds` unless that chapter is rewritten. Every `Lset-out`, `𝒟ₒ-inv`, trichotomy and finite
choice becomes a bounded conversion (class a, free), at 978 elimination sites in L.

## 4. Pilot

Trees under `_build/e1/pilot/`: `base` (the snapshot, staged code-only), `conv` (B1 with the book's opaque
stable atoms), `convT` (B1 with transparent atoms, for the heap-wall question). Each tree has its own
interface directory. Converted: `L.Coding.PairFormulas` and `L.Coding.Environment` (the L.Coding pilot:
`Environment` is the root of the coding layer's satisfaction, 0.93 s, with 16 `recΩ`/`bind♯` sites on
satisfaction; the heaviest L.Coding chapter, `CodeDomainAdequacy` at 8.9 s, imports 13 L.Coding chapters
whose exports change type, so it cannot be converted alone); `L.Axioms.Basic` (the `Ω♯r` chapter with the
most `rec♯` sites after `L.Choice.FiniteStageOrders`, whose sites are all construction-level, and the
chapter that decides the `L⊨Basic` row), with what it needs: `L.Definability`, `L.Constructible`,
`FOL.Manipulation.Relabelling`; plus a 16-line kit `E1.NN` (`ret¬¬`, `rec¬¬`, `recS`, `bind¬¬`, `map¬¬`, the
stable counterparts of `∣_∣♯`, `recΩ`, `rec♯`, `bind♯`, `map♯`). All seven typecheck (`--safe`, no holes).

**Lines** (nonblank code lines of the staged files):

| Chapter | Base | B1 | Added / removed |
| --- | --- | --- | --- |
| `L.Coding.PairFormulas` | 108 | 138 | +63 / −33 |
| `L.Coding.Environment` | 365 | 356 | +141 / −150 |
| `L.Definability` | 144 | 166 | +56 / −34 |
| `L.Constructible` | 140 | 135 | +5 / −10 |
| `L.Axioms.Basic` | 340 | 347 | +60 / −53 |
| `FOL.Manipulation.Relabelling` | 64 | 65 | +15 / −14 |
| kit `E1.NN` | 0 | 16 | +16 |
| **Total** | 1,161 | 1,223 | +356 / −294 (net +62, +5.3 %; +4.0 % without the kit) |

About 29 % of the lines were touched. The added lines come from two sources: the adequacy lemmas lost
their definitional match (with transparent sheaf atoms `γ ⊨ prAt q u v` unfolds to the very `∥ ∥♯`
predicates of `prChar-fwd`; with opaque stable atoms every atom needs `∈→`, `∈←`, `≈→`, `≈←`, 127
occurrences in the pilot) and the `¬¬` binds replace `∣_∣♯` and `map♯`. `Environment` shrank because its
`PairWitness`/`map-witness` wrapper became unnecessary.

**Time** (Q-8: own interface removed, dependencies warm, `Checking` count 1 verified; Q-11/Q-14: arms
alternated and reversed in one session, retired instructions from `/usr/bin/time -l` around Agda itself;
zero other Agda processes in every kept run; logs `pilot/logs/`, raw lines `pilot/results.txt`). Second
session, three arms, three cold runs each, module's own profile time:

| Module | Base ms | B1 opaque ms | B1 transparent ms | Δ opaque (median) | Δ transparent | Instructions base / opaque / transparent | Max RSS MiB |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `V.Constructions` (control) | 182, 190, 194 | 184, 197, 193 | 190, 181, 232 | +3 (+1.6 %) | +0 | 10.01 / 10.02 / 10.00 e9 | 264 / 264 / 264 |
| `L.Coding.PairFormulas` | 172, 170, 163 | 325, 306, 334 | 302, 291, 291 | +155 (+91 %) | +121 (+71 %) | 10.32 / 12.30 / 12.10 e9 | 253 / 267 / 264 |
| `L.Coding.Environment` | 928, 947, 928 | 934, 956, 965 | 965, 988, 1035 | +28 (+3.0 %) | +60 (+6.5 %) | 21.83 / 21.46 / 22.24 e9 | 331 / 340 / 398 |
| `L.Definability` | 261, 256, 251 | 336, 338, 331 | 322, 335, 331 | +80 (+31 %) | +75 (+29 %) | 11.41 / 12.47 / 12.38 e9 | 267 / 285 / 280 |
| `L.Axioms.Basic` | 972, 996, 985 | 1066, 1087, 1094 | 1050, 1053, 1075 | +102 (+10 %) | +68 (+6.9 %) | 22.75 / 24.11 / 23.79 e9 | 378 / 385 / 382 |

The first session (two arms, order base, B1, B1, base, base, B1) agrees: `PairFormulas` +148 ms,
`Environment` −54 ms, `Definability` +79, `Constructible` −10, `Axioms.Basic` +94, `Relabelling` −21; the six
converted modules summed 2,729 ms against 2,965 ms (+8.6 %). Each converted module pays roughly +0.05 to
+0.15 s, mostly in its adequacy lemmas (`prAt-adequate` 17 → 94 ms); the cost follows the number of
adequacy proofs, not the module size. No heap growth beyond 70 MiB.

**Findings for a B1 kit.**
- An inference trap: introducing a nested stable existential through the generic `ret¬¬` made
  `shiftPairAt-adequate.build` cost 5.27 s (module 6.2 s, 1.0 GiB): Agda solves the body of `¬¬♯ ?X` from
  the unfolded satisfaction relation (A-3, I-7). Written as `λ k → k ∣ … ∣₁` the module is back at 0.93 s.
  Rule for B1: introduce a stable `∨`/`∃` at a satisfaction type by the `λ` form or with the body given.
- Opaque atoms need the explicit conversions above; making them transparent (`convT`) works on the pilot
  modules with no wall and similar times, but it breaks inference of every implicit argument of the
  conversion helpers (`V.Hierarchy._∈_` is defined by recursion on the HIT, so it is not injective) and
  needed the conversions deleted rather than kept. The 8 GB wall of guide pitfall 7 was met at the
  module applications of the model structure (A-5, M-6), which the pilot does not reach; keep the atoms
  opaque unless `V.Model`, `L.Model` and `FOL.Absoluteness` are tested transparent first.
- `FOL.Manipulation.*` and `FOL.Coding` are typed at the sheaf truth values; `⊨-map` became generic in
  the truth family by replacing the connectives with those of `TruthValues` (no cost, −8 % time).

## 5. Estimate

**Scope.** 85 chapters in substance and 20 by one import line (105 of 123); 12 untouched.

**Lines.** The pilot touched 2.5 lines per semantic site (satisfaction lines, sheaf connectives, `recΩ`,
`Ω♯⁺` truth values; 137 sites in the pilot, 2,151 in the 85 chapters) and added a net 0.34 lines per site.
Extrapolated: about 5,400 lines added and 4,700 removed in the 85 chapters, net +700; the deleted bridge
(`sheafTruth`, `Agree`, `Uniform`, `Pullback`'s agreement paths, `SheafReading`, `agree`/`transferSetOf`
and the converted `L⊨Basic` record in `L.Model`, the second structure of `L.Constructible`, `stable⊨`,
`stable∨`, `stableInjL`, `stableInjCode`, `stableHoldsAt`) is about −270 lines, plus about +35 for a
direct stable `Δ₀-small`. Net about +450 lines (+1.6 % of 27,382); range −400 (if most chapters behave like
`Environment`) to +2,000 (if like `PairFormulas`).

**Cold time.** Per converted chapter +0.05 to +0.15 s (pilot), so +5 to +10 s over the 85 chapters, minus
1 to 2 s for the deleted bridge (the M7b per-module comparison against the 2026-10-11 control puts the
two-reading pieces at about 1.3 s: `V.Model` +0.48, `FOL.Absoluteness` +0.35, `L.Model` +0.15,
`FOL.ZFStructure` +0.11, `L.Stage` +0.11, `L.ExistentialReflection` +0.09). Net +3 to +9 s, that is 134 to
140 s against the M7 median 132.83 s. Peak RSS: no evidence of change (the heaviest modules set it, and the
pilot moved per-module RSS by less than 70 MiB).

**M7b's remaining gap** (131.1 s against 125.4 s for the 2026-10-11 control in one session, +5.7 s) would
become about +9 to +15 s. Most of today's gap is a diffuse +3 to +10 % in the `ds` chapters of the coding
and GCH layers (`CodeDomainAdequacy` +0.52 s, `SatisfactionClauseSemantics` +0.60 s, `HullCounting` +0.48 s,
`EnvironmentTower` +0.44 s), which B1 does not touch in a way that would remove it; finding its cause is a
separate study.

**Waves** (each one Opus implementer, coordinator verification, one local commit, as in TASKS 21):

| Wave | Content | Size |
| --- | --- | --- |
| W0 | kit in `Base.InternalClassical` (the `¬¬♯` eliminators, stable small-copy lemmas for `∧ ∨ ⇒ ∀ ∃`); `V.Hierarchy` exports `_∈ᵗ_`; `FOL.Manipulation.*`, `FOL.Coding` generic in the truth family; direct stable `Δ₀-small` in `V.Model` | 12 semantic + 2 mechanical chapters, 1.9k lines |
| W1 | L core: `L.Definability`, `L.Constructible` (one structure), `L.Absoluteness`, `L.Axioms.{Basic, Numerals, Infinity, Separation}`, `L⊨Basic` in `L.Model` | 9 + 5 chapters, 1.9k lines, 3.4 s |
| W2 | `L.Coding.*` (adequacy lemmas, `-out` lemmas to `¬¬`, the bounding lemma of `Injection`) | 27 + 4 chapters, 6.8k lines, 38.5 s |
| W3 | reflection, recursion, hierarchy, full axioms, power set, `L.Choice.*`, `L⊨ZF`/`L⊨ZFC` in `L.Model` | 17 + 3 chapters, 6.3k lines, 23.2 s |
| W4 | `L.Cardinal`, `CantorBernstein`, `CardinalAbove`, `InjectionComposition`, `DefinableInjection`, `L.GCH.*` (`InjL` as `¬¬`) | 20 + 6 chapters, 8.5k lines, 49.1 s |
| W5 | delete `sheafTruth`, `Agree`, `Uniform`, the two-level `Connectives` and the deprecated sheaf exports; prose, glossary, catalog; M7-style acceptance | all |

A wave replaces the exports of its chapters and converts every consumer of a changed export in the same
commit; where that would reach too far up, it keeps the old sheaf-form export, derived through `agree`
(available wherever `ds` is), until the consumer's wave. The sheaf reading is therefore deleted only in W5.

**Risks.**
- Heap walls (A-5, M-6) if the stable atoms are made transparent; keep them opaque (measured above) unless
  tested at `V.Model`, `L.Model` and `FOL.Absoluteness` first.
- Inference traps at satisfaction types (the 5.27 s `build`); the kit rule above and per-module cold timing
  of every converted chapter (Q-29) catch them.
- Proofs that rely on the elimination of the HIT: kept for construction-level facts in B1. The census found
  no semantic existential eliminated into data or `Acc♯` outside bounded cases or `ds` chapters; W3 and W4
  must still check each `Acc♯` and `extract` site of their chapters by hand.
- API churn: the `-out` lemmas of `L.Coding` change type, so W2 is wide; it is also where the time risk
  concentrates (38.5 s of profile).
- `research/forcing` (341 modules) must back-merge and migrate; doing B1 before M8 avoids two migrations.

**Prose.** The sheaf/stable distinction is discussed in 21 chapters (45 mentions of "sheaf reading", 97 of
"stable reading" in English). Removed or rewritten: the section "Two readings" of `L.Model` (43 mentions),
"The stable reading" of `L.Constructible`, the `SheafReading` text of `V.Model`, the `sheafTruth`/`Agree`/
`Uniform` text of `FOL.ZFStructure`, the two-level connectives of `Base.DoubleNegationSheaf` and
`Base.InternalClassical` (the principle "the reflector depends on the test level" keeps one case), the
parameter sentences of the GCH chapters; the glossary entry `stable-reading` becomes the only reading. The
"two readings" of relativization and absoluteness (`FOL.Absoluteness`, `L.Absoluteness`) are a different
subject and stay.

## 6. Recommendation

**B1, not B2, if the owner wants a single reading; decide before M8.** Reasons:

- The mathematics allows it at no assumption cost: M3's `stable∃L` shows that the two readings agree on L
  under `ds`, and this study found no `Ω♯r` chapter whose eliminations would need `ds`.
- It removes the bridge (`sheafTruth`, `agree`, `transferSetOf`, `SheafReading`, two structures, the
  stability lemmas of sheaf notions) and the exposition of two readings; the design rule of the guide
  (strong existence where a construction gives it) is kept.
- It is not a performance or size measure: expect about +1.6 % lines and +2 to +7 % cold time, six waves of
  the size of M3/M4, and no reduction of M7b's gap.
- B2 throws away free elimination power (guide §6), changes or forces a rewrite of the `L⊨Basic` row, puts
  `ds` into `L.Choice.StageOrders`, and rewrites every one of the 978 eliminations in L.

Gates for B1: each wave `make check` and per-module paired cold times of its converted chapters (stop and
report if a chapter rises by more than 25 % and 0.5 s at once, or any check passes 2 GiB); W3, W4, W5 also
`make milestone-lint`; after W2 and after W5 a whole-tree `make typecheck-cold` (three runs, H-14): stop
for an owner decision if the median exceeds 139.5 s (M7 median +5 %). The assumption gate must report the
same parameters for every chapter as today, and the ledger rows of `V⊨ZF`, `L⊨Basic`, `L⊨ZF`, `L⊨ZFC`,
`L⊨GCH` must be unchanged. If W2 already exceeds its share of the budget, stop there: W0 and W1 are useful
on their own (generic `FOL.Manipulation`, one structure for L's basic axioms) and the bridge keeps the rest
consistent.
