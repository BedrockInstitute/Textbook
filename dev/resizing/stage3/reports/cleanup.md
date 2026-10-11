# Behavior-preserving cleanup, five groups (2026-10-11)

Scope: the five cleanup groups of the coordinator brief (remaining duplicates, the `ZFLift`
parameter, named axiom types, the code observations of `TASKS.md` section 6 and the candidates
of section 18). Working tree: `research/resizing`, started at `3e492ec0`. During the work the
coordinator committed `51a77362`, `6466e3eb` and `5c32918b` (Origin, Base.ResizedLEM,
L.GCH.CardinalRepresentative, L.GCH.BelowSuccessorCardinal, catalog, READMEs); none of those
files was edited here. Rule IDs refer to `dev/cubical-agda-performance.md`.

## Result

| metric | before (`3e492ec0`) | after |
|---|---|---|
| nonblank Agda code lines (`count-agda.py`) | 26,975 | 26,923 from this work (-52); the tree reads 26,922 with the coordinator's Origin commit (-1) |
| `make typecheck-cold`, Agda real | same-session control at `3e492ec0`: 133.30 s, 132.65 s | **129.87 s, 130.69 s** |
| peak RSS (`/usr/bin/time -l`) | control: 1,825,423,360 B = 1.70 GiB (both) | **1,663,746,048 B = 1.55 GiB; 1,688,846,336 B = 1.57 GiB** |

- Time: -2.7 s (-2 %) against the same-session control, inside the Q-10 band. The brief's
  123.35 s comes from another session; this session's machine ran about 10 s slower for the
  identical HEAD bytes (Q-14).
- Peak RSS: -8 % against the control. Above 1 GB this is a GC-phase figure (H-14) and is
  reported, not claimed as a gain.
- One regression was found and removed on the way, see "Named axiom types" below.

## Item 1: remaining duplicates (done)

| duplicate | decision | evidence |
|---|---|---|
| `Holds F x y` in L.GCH.OrderType, L.GCH.OmegaRecursion, L.GCH.HullCounting | **unified** in `L.Coding.Model` (reading position 49, before all users at 104 to 121), next to `appC-adequate`, whose right-hand side it names. No new import edge: every user already imported `L.Coding.Model` with a `using` list; `Holds` was added to those lists, and SuccessorIntoPowerSet, CardinalSquareLaw, StageCountingTools and ConstructibleHull now take it from there instead of from OrderType. The private `Holds` of the single-valuedness module in `L.Coding.Model` is replaced by `Holds (lookup f γ)` in `svAt-out` and `svAt-in`. | `src/L/Coding/Model.lagda.md:420-430` |
| `ρ : Fin 2 → Fin 3` and its agreement lemma in L.Recursion.Graph, L.GCH.ConstructibleHull (`ρf`, `agf`), L.GCH.LeastWitnessMap (`ρ`, `ag`), and the variant in L.GCH.OmegaRecursion | **unified** as `skip : ∀ {n} → Fin 2 → Fin (suc (suc (suc n)))` at top level of `FOL.Manipulation.Renaming` (position 15, already imported by all four users) and the corollary `⊨-skip` inside `Sat`, which also absorbs the four agreement lemmas. The `n` index covers the OmegaRecursion variant (tail `x ∷ γ`). `skip` sits outside the `Sat` frame (M-6). | `src/FOL/Manipulation/Renaming.lagda.md` (Construction `skip`, Corollary `⊨-skip`) |
| `FOL.Absoluteness.wk-ev` versus the private `ev-wk` of FOL.ZFStructure | **unified**: `ev-wk` moved out of the private block of `Semantic` (one new `private` line for the two computations after it); Absoluteness uses `HV.ev-wk` of the outer hyperdoctrine. FOL.Syntax untouched. | `src/FOL/ZFStructure.lagda.md:388`, `src/FOL/Absoluteness.lagda.md:242` |

Line effect: Renaming +10, ZFStructure +1, Absoluteness -3, Graph -6, ConstructibleHull,
LeastWitnessMap and OmegaRecursion -7 to -11 each (together with other items in those files).

## Item 2: `ZFLift` and `BasicLift` parameters (done)

Neither record's fields used the parameter. `record ZFLift` and `record BasicLift` now take no
parameter; `assemble : isZF₀Model → ZFLift → isZFModel` and
`assembleBasic : isBasicModel → BasicLift → isZFModel`. Consumers: `liftV` in V.Model
(`ZFLift`), `liftL` in L.Model (`BasicLift`). **Origin did not change**: no type in Origin
mentions either record. Prose in FOL.ZFModel says that the lift records take no parameter.
L.Model checks 0.22 s faster (its `liftL` type no longer carries `L⊨Basic Ω♯r`).

## Item 3: named axiom types (done, partly reverted after measurement)

Restated by name, statements definitionally unchanged:

- V.Model: `emptyZ : EmptySet`, `pairZ : Pairing`, `numeral-zero : NumeralZero #_`,
  `infinityZ : Infinity #_`, `separationΔ₀ : SeparationΔ₀`, `unionZ : Union`,
  `powerZ : PowerSet`, `separationNullResizing : NullResizing ℓ → Separation`.
- L.Axioms.Basic: `extensionalL : Extensionality`, `foundationL : Foundation` (was
  `WL.WellFounded♯`), `hasEmptyL : EmptySet`, `hasPairL : Pairing`, `hasUnionL : Union`.
- L.Axioms.Power `hasPowerL : PowerSet`; L.Axioms.Infinity `hasInfinityL : Infinity numeralL`;
  L.Axioms.Numerals `numeralL-zero : NumeralZero numeralL`, `numeralL-suc : NumeralSuc numeralL`.

**Reverted**: `hasSeparationL`, `hasReplacementL` (L.Axioms.Full) and `separateΔ₀`
(L.Axioms.Separation) keep their hand-written types. The named types `Separation`,
`SeparationΔ₀` and `Replacement` read satisfaction through `FOL.Semantics.At` of
`FOL.ZFModel 𝒮ʟ`, while the L chapters and their consumers use the satisfaction `_⊨_` of
`L.Constructible`. With the named types, L.Coding.CodeSet (untouched) went from 2.80 s to
10.8 s cold (paired, own interface removed, dependencies warm; whole-tree profile 1,844 ms to
9,711 ms): `hasSeparationL` applied at a concrete code formula made the two satisfaction
spellings meet in a conversion (C-1, C-15). After the revert CodeSet is 2.80 / 2.72 s against
2.80 / 2.73 s at HEAD. In V.Model the satisfaction is the same `At` spelling as in
FOL.ZFModel, so V keeps the named types. The first per-module sweep covered only touched
modules and missed this consumer; the whole-tree `--profile=modules` comparison found it (Q-20,
M-18).

## Item 4: code observations of TASKS section 6

| observation | status |
|---|---|
| `NumeralBound.BoundOver` unused `ordλ` | **done**: removed from `BoundOver` and `Bound` (both only passed it on); caller `HierarchyDescription` `module B = Bound lam succ ∅∈λ`. Module telescope change, listed below. |
| unused alias `E` in Quantification and SatisfactionClauseSemantics | **already fixed** (no alias `E`; in SatisfactionClauseSemantics `E` is a used parameter of `Frame`, line 741) |
| `CodeShape.Peel.UnSame`, `IsLevelₚ`, module `WP` in `accByLevel` | already gone |
| `payN` unreachable fallback | **report only**: `payN : ℕ → Formula S (9 + m)` is total on `ℕ` so that clauses use numerals (`src/L/Coding/CodeDomain.lagda.md:381-458`); the fallback is required by totality and only disappears by defining `pay` on `Fin 10` with constructor patterns. |
| PinnedRecursion helper `at` with unused `refl` argument | **done**: the trivial equation argument is gone, ten call sites lose `refl` (`src/L/Coding/PinnedRecursion.lagda.md:259-309`). The unused `open Connectives` was already gone. |
| `tableBuild` equation always `refl` | **report only, kept on purpose**: the body works at a variable `φ` and passes `qφ` to `PairGraph-in`/`PairGraph-out` (C-9); the prose says so (`src/L/Hierarchy.lagda.md:958-973`). |
| `codeOrder-fill` and `codeOrder-rep` recompute `qz` | **done**: one private lemma `limitPair-fst` (`src/L/Choice/LimitStageOrder.lagda.md`, after `cond-out`), used in both proofs; -4 lines. |
| `isProp∈` duplicating `isProp∈ᵗ` | already fixed (redundancy report, change 10) |
| `StepAt` in OrderTable and NameComparison | **report only, different formulas**: `L/Choice/OrderTable.lagda.md:599` `StepAt v b f = extAt v (Cond b f)` (three positions); `L/Choice/NameComparison.lagda.md:2357` `StepAt R P B C C₀ x y = ∃₆ (StepBody …)` (seven positions). `L.Coding.HierarchySequence` has a third `StepAt` (imported by L.Hierarchy:47). |
| `ZFLift zf₀` | done, item 2 |
| `Answers`, `Below`, `Below′` meanings | **report only**: `Answers` is a sheaf implication `SatEx ψ ρ ⇒̃ Wit ψ ρ σ` in L/ExistentialReflection:305 but a type defined by recursion on the formula in L/FormulaReflection:105. `Below` is membership of every environment entry in `Lset σ` (L/ExistentialReflection:140), membership of `c .fst` in `Lset σ` (L/Axioms/Separation:369, identical to top-level `Below′ σ c` at :777), a pair membership in a relation (L/Choice/NameComparison:1982), a small predecessor type (L/Choice/FiniteStageOrders:833), the stage order on points (same file :2246), inclusion of a closure in `C` (L/Coding/CodeConstructibility:1130), and an order-type predecessor (L/GCH/CardinalSquareLaw:3501). |
| PinnedRecursion catalog title versus H1 | **report only**: catalog "Recursion pinned to a subcode-closed index set"; H1 "Pinning recursion on a subcode-closed domain". The zh and ja strings differ in the same way. |

## Item 5: candidates of TASKS section 18

| candidate | status |
|---|---|
| `HullExt.refute` | **done**: `hullExt` is now proved directly as `extensionality x y fwd bwd`; `refute`, its double-negation detour through `null→stableˢ` at `x ≡ y`, and the imports `sep`, `trunc`, `locallySmall` are gone (`src/L/GCH/SkolemHull.lagda.md`, HullExt). |
| `decode-num` versus `ω-num` | **report only**: different statements (`q .fst ≡ # n` in `V♯` versus `nn k ≡ q` in `S`) in different scopes (`src/L/GCH/ConstructibleHull.lagda.md:3661`, `src/L/GCH/OmegaRecursion.lagda.md:996`); deriving one from the other saves no line. |
| `SemV` in ConstructibleHull, `module SV` in CardinalAbove | already gone |
| unused aliases in `Condense′` | **done**: `module T` and `module HSH` removed, `TB` loses `Φ`, `HI` loses `hullStep-suc`, `hullStep-in`, `depth`; after item 5's `Z⊆` cascade also `hullStep⊆Hull` and the now unconsumed `Condense′.hullStep⊆Hull` (M-14). |
| unused names in `HullStage` | **done**: `ASt` loses `wL`, `H` loses `module XInM`, `val-in-Hull`, `inStg` (no consumer in the tree). |
| `κ∉ω` in `succ-into-power` | **done** (statement change, below) |
| `oβ` in `finite-excl-ω` | **done** (statement change); the local `og` in CardinalSquareLaw `col-fin` became dead and was removed with the import `ω-mem-ord`. |
| two hypotheses of `CardAboveLᵀ` | **done** (statement change); the import `ω` of CardinalAbove became unused and was removed. |
| `Z⊆` in `OneStep` | **done** (statement change); cascade in HullCounting: `step-count` loses the hypothesis, `iter⊆L` and the alias `HSH` became dead and were removed, `HullStage` is no longer imported. |
| Gödel order not an `SWO♯` | **report only**: `_≺_` at `src/L/Ordinal/SquareLaw.lagda.md:629` has `tri≺` and well-foundedness but no irreflexivity or transitivity lemma. |
| "Δ₀ description" titles | **report only, titles unchanged**: `src/L/GCH/SatisfactionDescription.lagda.md:6` has no `Δ₀` certificate; one is easy, about three lines in an `unfolding satAt` block, `δ-∧` of the existing `Δ₀-towerAt` (EnvironmentTower:648), `Δ₀-codesAt` (CodeDomain:705) and `Δ₀-tableAt` (SatisfactionClauses:654). `src/L/GCH/DefinablePowerSetDescription.lagda.md:6` has none either; a certificate is moderate work, since `checkΔ₀` cannot see through the opaque `satAt`, so the δ-constructors of `memAt`, `allAt`, `singleOf`, `definesB` must be written by hand. Otherwise both titles should say "bounded". `src/L/GCH/HierarchyDescription.lagda.md:6` has a certificate (`Δ₀-stageFo`). |

Further cascade, not done (owner decision): after `CardAboveLᵀ` lost two hypotheses,
`succCardExists` and the estimate type `SuccCardExists` in L.GCH.Assembly carry `cκ` and
`κ∉ω` without using them; `no-fin` in CardinalSquareLaw:1921 carries `ob` without using it.

## Statement changes (all pure deletions, every caller in this tree)

- `ZFLift`, `BasicLift`: parameter removed; `assemble`, `assembleBasic` types follow.
- `L.Coding.NumeralBound.BoundOver`, `Bound`: parameter `ordλ` removed.
- `L.GCH.Assembly.SuccIntoPower zf`: hypothesis `κ .fst ∈ᵗ ω → ⊥₀` removed (caller in `gch-from-internal-bill`, provider `succ-into-power`). `GCHStatement`, `L⊨GCH` and L.GCH.Theorem are unchanged.
- `L.InjectionComposition.finite-excl-ω`: hypothesis `IsOrd β` removed (two callers in CardinalSquareLaw).
- `L.CardinalAbove.CardAboveLᵀ`: hypotheses `IsCardinalL κ` and `κ .fst ∈ᵗ ω → ⊥₀` removed; the theorem `CardAboveL` now holds for every constructible ordinal (caller `succCardExists`). Prose in the three languages says so.
- `L.GCH.HullCounting.OneStep` and `step-count`: hypothesis `Z⊆` removed.
- `L.Coding.Model.svAt-out`, `svAt-in`: spelled with `Holds (lookup f γ)` (same type).
- Item 3 types: definitionally equal restatements.

## Per-module timings (Q-8)

Own interface removed, dependencies warm, `Checking <Module>` present, exit 0, order A B B A;
A is a staged HEAD snapshot, B the final tree. Seconds:

| module | HEAD | final | delta |
|---|---|---|---|
| L.GCH.ConstructibleHull | 13.25, 13.03 (13.63, 13.19) | 12.82, 13.21 (13.71, 12.66) | -0.12 (-0.22) |
| L.GCH.HullCounting | 9.64, 9.72 | 8.98, 8.78 | -0.80 |
| L.Coding.CodeDomainAdequacy | 9.59, 9.75 | 9.59, 9.76 | +0.01 |
| L.GCH.CardinalSquareLaw | 7.16, 7.35 | 7.25, 7.22 | -0.02 |
| L.Coding.PinnedRecursion | 6.36, 6.41 | 6.37, 6.36 | -0.02 |
| L.GCH.SkolemHull | 5.21, 5.22 | 5.37, 5.32 | +0.13 |
| L.GCH.HierarchyDescription | 4.95, 5.09 | 5.06, 5.13 | +0.08 |
| L.GCH.FiniteSequenceCoding | 4.96, 4.63 | 4.87, 5.01 | +0.14 |
| L.Coding.EnvironmentTower | 4.62, 4.44 | 4.46, 4.38 | -0.11 |
| L.GCH.StageCountingTools | 4.22, 4.27 | 4.43, 4.32 | +0.13 |
| L.GCH.BoundedSubset | 4.05, 3.79 | 3.74, 3.78 | -0.16 |
| L.GCH.DefinablePowerSetDescription | 3.17, 3.06 | 3.28, 3.05 | +0.05 |
| L.GCH.OrderType | 2.98, 2.95 | 3.02, 2.99 | +0.04 |
| L.InjectionComposition | 2.88, 2.62 | 2.67, 2.64 | -0.09 |
| L.Coding.CodeSet | 2.80, 2.72 | 2.80, 2.73 | +0.00 |
| L.Choice.LimitStageOrder | 2.55, 2.56 | 2.57, 2.59 | +0.03 |
| L.GCH.SuccessorIntoPowerSet | 2.49, 2.47 | 2.44, 2.54 | +0.01 |
| L.GCH.LeastWitnessMap | 2.35, 2.43 | 2.25, 2.30 | -0.12 |
| L.Model | 2.01, 2.00 | 1.82, 1.75 | -0.22 |
| L.GCH.Assembly | 1.99, 1.97 | 1.97, 1.97 | -0.01 |

Modules below 2 s (FOL.ZFStructure, FOL.Absoluteness, FOL.ZFModel, FOL.Manipulation.Renaming,
V.Model, L.Axioms.Basic, Full, Power, Numerals, Infinity, Separation, L.Recursion.Graph,
L.Coding.Model, NumeralBound, Injection, EnvironmentSet, L.CardinalAbove,
L.GCH.OmegaRecursion) moved by -0.11 to +0.14 s. No module is slower beyond max(0.5 s, 5 %).
The first sweep (33 modules) ran before the item 3 revert. Nine modules were measured again
after it: CodeSet, EnvironmentTower, HierarchyDescription, CodeDomainAdequacy,
DefinablePowerSetDescription and BoundedSubset show the second run in the table, and
ConstructibleHull shows it in parentheses; L.Axioms.Full and L.Axioms.Separation, back at HEAD
bytes, gave +0.01 s and -0.02 s.

## Gates

| command | exit |
|---|---|
| `make typecheck LOCAL_PARALLEL=0`, six rounds | 2 (missing `Holds` import in ConstructibleHull, fixed), then 0, 0, 0, 0, 0 |
| `make check` | 0 (textbook-lint 0 errors; no warning names a changed file) |
| `make milestone-lint` | 0 (122 source modules consumed by Origin) |
| `.venv/bin/python scripts/gate/check-glossary.py --check` | 0 |
| `lint-agda.py`, `lint-prose.py --check` | 0, 0 |
| `check-literary-exposition.py --check`, 28 changed chapters | 0 for 23; 1 for L/Axioms/Basic, L/Axioms/Numerals, L/Recursion/Graph, V/Model (2 fence-size findings each, the same counts as at `3e492ec0`) |
| `check-literary-exposition.py --json`, whole tree | 119 findings, as at `3e492ec0`; no file above its HEAD count |
| `/usr/bin/time -l make typecheck-cold`, final tree | 0, 0 (123 modules each) |

The HEAD comparison used a `git archive 3e492ec0` export with `.venv` linked. An intermediate
`L/Coding/Model` fence-size finding (a fence of six lines after moving `private`) was fixed by
splitting the `at` lemma into statement and proof.

## Coordinator addition

`src/L/GCH/Assembly.lagda.md`, prose only: the three mentions of "Theorem 0" before
`byCases` now read "internal excluded middle one level up" in en, zh and ja.

## Files touched

`src/FOL/Absoluteness.lagda.md`, `src/FOL/Manipulation/Renaming.lagda.md`,
`src/FOL/ZFModel.lagda.md`, `src/FOL/ZFStructure.lagda.md`, `src/V/Model.lagda.md`,
`src/L/Model.lagda.md`, `src/L/Axioms/Basic.lagda.md`, `src/L/Axioms/Infinity.lagda.md`,
`src/L/Axioms/Numerals.lagda.md`, `src/L/Axioms/Power.lagda.md`,
`src/L/CardinalAbove.lagda.md`, `src/L/InjectionComposition.lagda.md`,
`src/L/Recursion/Graph.lagda.md`, `src/L/Choice/LimitStageOrder.lagda.md`,
`src/L/Coding/Model.lagda.md`, `src/L/Coding/NumeralBound.lagda.md`,
`src/L/Coding/PinnedRecursion.lagda.md`, `src/L/GCH/Assembly.lagda.md`,
`src/L/GCH/CardinalSquareLaw.lagda.md`, `src/L/GCH/ConstructibleHull.lagda.md`,
`src/L/GCH/HierarchyDescription.lagda.md`, `src/L/GCH/HullCounting.lagda.md`,
`src/L/GCH/LeastWitnessMap.lagda.md`, `src/L/GCH/OmegaRecursion.lagda.md`,
`src/L/GCH/OrderType.lagda.md`, `src/L/GCH/SkolemHull.lagda.md`,
`src/L/GCH/StageCountingTools.lagda.md`, `src/L/GCH/SuccessorIntoPowerSet.lagda.md`, and this
report. L.Axioms.Full and L.Axioms.Separation were edited and restored to HEAD.

Not touched: FOL.Syntax, Origin, `site/glossary.toml`, `site/reading-catalog.json`,
`human_reviewed` flags, `outcrop/`, `scripts/`, the Makefile. No git state was changed. Agda
always ran with `GHCRTS="-A64m -I0 -M8g"`, one process of this work at a time, after a
`pgrep` wait; twice the wait covered other agents' interaction processes.

## Follow-up: further unused hypotheses (owner-approved, after `3f4819e6`)

Deleted, every caller in this tree, pure deletions:

- `L.GCH.Assembly.SuccCardExists`: hypotheses `IsCardinalL κ` and `κ .fst ∈ᵗ ω → ⊥₀`
  removed; `succCardExists κ oκ`; caller `gch-from-internal-bill` now calls
  `succCardExists κ ordκ`. The estimate now says that every constructible ordinal has a
  successor cardinal; the definition, section, theorem and recap prose say so in en, zh and ja.
- `L.GCH.CardinalSquareLaw.no-fin`: hypothesis `IsOrd (b .fst)` removed; callers in
  CardinalSquareLaw (`μ∉ω`), `L.GCH.StageInjection:857` and `L.GCH.FiniteSequenceCoding:2149`.
  The lemma prose notes that a member of `ω` is already an ordinal.

The chain stops there. `gch-from-internal-bill` still uses `cardκ` and `κ∉ω` for
`power-into-succ`; they are bound by `GCHStatement`, which is unchanged. `oμ` stays used in
all three `no-fin` callers. Origin, `L⊨GCH`, `L⊨ZFC` and `V⊨ZF` are unchanged. Lines: -1
(the `SuccCardExists` type).

| check | result |
|---|---|
| `make typecheck LOCAL_PARALLEL=0` | first run exit 2 (two `no-fin` callers outside CardinalSquareLaw), then 0 |
| per-module, A = tree of `3f4819e6`, B = follow-up, order A B B A | Assembly 2.00, 2.00 / 1.98, 2.08 s; CardinalSquareLaw 7.12, 7.11 / 7.22, 7.12 s; StageInjection 3.99, 3.97 / 4.00, 4.24 s; FiniteSequenceCoding 4.45, 4.54 / 4.46, 4.49 s. Largest delta +0.14 s, below max(0.5 s, 5 %). |
| `check-literary-exposition.py --check` on the four chapters | 0, 0, 0, 0 |
| `check-glossary.py --check`, `lint-agda.py`, `lint-prose.py --check` | 0, 0, 0 |

Files: `src/L/GCH/Assembly.lagda.md`, `src/L/GCH/CardinalSquareLaw.lagda.md`,
`src/L/GCH/StageInjection.lagda.md`, `src/L/GCH/FiniteSequenceCoding.lagda.md`, this report.
