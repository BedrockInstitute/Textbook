# Wave M3 audit (DESIGN W3a): the `nr` path of the L core

Date: 2026-10-13. Worktree `.worktrees/resizing` at `dd879cce`. Written before any edit to `src/`.
Line numbers refer to that commit.

## 0. Result

No stop-rule hit. Every consumer on the `nr` path can keep the sheaf (strong) form, because under
the description principle the sheaf reading and the stable reading of every formula agree on `L`.

The key lemma, checked in a scratch probe (`_build/typecheck/src/M3Probe.agda`, exit 0, 1 s,
266 MB):

> **Stable existence over `L`.** Assume `ds : Description ℓ` and `Ω♯r`. Let `A : SL → Ω♯⁺ ℓ` be a
> family of stable propositions over the constructible sets (`SL = Σ x. isL x`). Then
> `¬¬ ∃̃[ y ] A y → ∃̃[ y ] A y`, where `∃̃` is the sheaf existential `∥ Σ ∥♯[ ℓ ]`.

Proof. Let `Here α = ¬¬ Σ y. (y ∈ Lset α) × A y`, a stable class of ordinals. It is ¬¬-inhabited,
because every constructible `y` lies in some stage (`isL`). By the D5 pattern (description principle,
∈-induction, trichotomy of ordinals) its least member `α` exists as data. The stage `Lset α` is a
presented set; stable resizing (`Description→StableResizing`) gives small copies `Q m` of
`A (elt m)` for its members `m : ⟪ Lset α ⟫`, so `R = ∥ Σ m. Q m ∥` is a proposition of level `ℓ`.
`R` is irrefutable (from `Here α`) and implies the sheaf existential, which is null at `ℓ`; so the
sheaf existential holds.

Consequences, by induction on formulas (atoms are stable: membership has small copies, equality
by `stable≡V♯`; `∧ ⇒ ∀ ∀∈ ⊥` preserve stability; `∨` by stable-resizing copies; `∃ ∃∈` by the lemma):

1. the sheaf reading `γ ⊨ φ` of every formula on `L` is stable (`¬¬`-closed);
2. the sheaf and stable readings of every formula on `L` are equivalent (same induction, the `∨`
   and `∃` cases use 1);
3. for `Δ₀` formulas 1 and 2 hold with `Ω♯r` alone (small copies of the sheaf reading through
   `abs₀` and `V.Model.Δ₀-small`).

So the guide's table row "unbounded existence over the whole carrier, several solutions:
`NullResizing` in general" does not apply to `L`: an unbounded existential over `L` is a bounded one
over a stage that the description principle supplies as data.

## 1. Sites on the `nr` path of the L core

Scope: the import closure of `L.Model` through modules that take `nr` (29 modules), plus the pass-
through chapters outside it whose only use of `nr` is to pass it to those modules.

### 1.1 Direct consumption of `nr`

| Site | Pattern | Predicate | Class | Replacement |
| --- | --- | --- | --- | --- |
| `L/ExistentialReflection:331` `answered` | `Classical.byCases nr (SatEx ψ ρ)` into a null goal | sheaf ∃ over `L` | unbounded | not needed: `¬¬ Σ α. IsOrd α × AnswersWitness α` holds with no assumption (case split inside `¬¬`) |
| `L/ExistentialReflection:361` `pick` | `leastOrd` with `nr` copies of `AnswersWitness` | `SatEx ⇒̃ Wit σ`, sheaf ∃ over `L` | unbounded | least stage as data from `ds` (D5 pattern, new `describeLeastOrd`); stability of `AnswersWitness` from the lemma |
| `L/FormulaReflection:870` `reflect∀.bwd` | `null→stableˢ … (nr …)` | sheaf `(x ∷ γ) ⊨ χ` | unbounded | stability of the sheaf reading (consequence 1) |
| `L/Axioms/Power:144` `rsz` | `nr (isL v) (nullIsL v)` | `isL v`, sheaf ∃ over ordinals of `V♯` | unbounded | `sr (isL v)` with the stability of `isL` (least stage from `ds`); the stage of each member is still needed as data, so the chapter consumes `ds`, not `sr` alone (DESIGN 2.3 row `L/Axioms/Power` was an estimate) |

### 1.2 Full separation and replacement (`L/Axioms/Full`) and their consumers

`hasSeparationL` (`L/Axioms/Full:176`) and `hasReplacementL` (`:318`) keep their sheaf statements.
Reflection runs in the sheaf reading as before; its three `nr` uses are replaced as in 1.1. The model
`L⊨ZF` is read in the stable reading and its fields are transferred by consequence 2.

| Site | Formula | Class | Replacement |
| --- | --- | --- | --- |
| `L/Axioms/Power:321` | `subFo a = ∀̇∈ var₀ (var₀ ∈̇ con a)` | bounded (`Δ₀`) | unchanged |
| `L/Choice/EarliestDisagreement:365,407` | `RelCond` (∃∈ over constants, `prAtL`, `PrecedesAt`) | bounded quantifiers, unbounded helper formulas | readings agree; keep the sheaf form |
| `L/Choice/EarliestDisagreement:3472` | replacement over `ωʟ`, graph `φ` | unbounded, unique values | readings agree; keep |
| `L/Choice/LimitStageOrder:1697` | `Cond₀ = ∃̇ ∃̇ (prAtL … ∧̇ LimitOrdAt …)` | unbounded (pinned) | readings agree; keep |
| `L/Choice/OrderTable:877` | `Cond₀ A H` | unbounded (pinned) | readings agree; keep |
| `L/Coding/CodeSet:484` | `isCodeAny A` | unbounded | readings agree; keep |
| `L/Coding/EnvironmentSet:401` | `envFo n = ∃̇ ∃̇ (pinned ∧̇ envOverAt …)` | unbounded (pinned) | readings agree; keep |
| `L/Coding/EnvironmentTower:174` | `towerFo` (three ∃̇, `envSetAt` with an unbounded ∀) | unbounded | readings agree; keep |
| `L/Coding/Satisfaction:194` | `cond φ` for every formula `φ` | unbounded (`tmIs` witnesses) | readings agree; keep |
| `L/Coding/UniformSatisfaction:507` | `Of satRec` (graph `satGraph B`) | unbounded | readings agree; keep |
| `L/Hierarchy:1231` | replacement, graph `φ` | unbounded | readings agree; keep |
| `L/Recursion:251` | `Of`, any graph | arbitrary | readings agree; keep |
| `L/Choice/Transversal:512` | `separate (LsetS β oβ) (Pick a rel)` of the model | unbounded | the choice set is separated with `hasSeparationL` (sheaf); the model supplies only `_∩_` |

### 1.3 Other names on the list

| Name | Sites in scope | Class |
| --- | --- | --- |
| `extract` | `L/Recursion:453` (`mereFunct`), `L/Hierarchy:916,930`, `L/Coding/EnvironmentSet:854` | same-level extraction (`isSheafL`, sheaf at `ℓ`), free; not on the `nr` path |
| `leastOrd` | `L/Stage:313` (sheaf, small copies); `L/ExistentialReflection:361` (1.1) | the `L.Stage` lemma stays; the reflection site moves to `describeLeastOrd` |
| `leastOf` | `L/WellOrder/Base:474` (`module Least nr`) | outside the M3 closure; consumer `L/GCH/LeastWitnessMap` (M4) |
| `rec♯` | many, all eliminations of sheaf facts into null goals | unaffected: the internal reading stays the sheaf reading |
| `Classical.byCases` | `L/ExistentialReflection:331` (1.1); `L/WellOrder/Base:476`, `L/GCH/Assembly:321`, `L/GCH/CardinalRepresentative:227`, `L/GCH/BelowSuccessorCardinal:278` | the last four are M4 |
| `null→stableˢ … (nr …)` | `L/FormulaReflection:870` (1.1) | |

## 2. Statements after M3

- `L⊨Basic : (Ω♯r) → isBasicModel` in the stable reading (`Stable.𝒮ʟ`, `stableTruth`): the sheaf
  proofs realize the same sets; membership is stable, and `Δ₀` formulas agree by consequence 3.
- `liftL`, `L⊨ZF`, `L⊨ZFC`, `isInnerModelL : (ds) (Ω♯r) → …` in the stable reading; separation and
  replacement by consequence 2, replacement through `replacement-from-data` with stable extraction
  on `L` (the lemma plus `isSheafL`), power set from the sheaf proof (`ds`, see 1.1).
- Ledger: construction `Ω♯r`; basic axioms nothing more; separation, replacement, power set and
  choice `ds`.

## 3. Module parameters

- `nr` becomes `ds` in the 33 modules whose only use of `nr` is the reflection path (the L.Model
  closure and the pass-through chapters `L.Recursion.Graph`, `L.DefinableInjection`,
  `L.InjectionComposition`, `L.Coding.CodeDomainAdequacy`, `L.Coding.SatisfactionGraphSet`).
- M4 chapters keep `nr` (`L.CardinalAbove`, `L.GCH.*`): their 66 imports of the modules above pass
  `NullResizing→Description nr`; `L.GCH.Theorem` assembles the sheaf-reading model for
  `GCHStatement` locally until M4 restates it.

## 4. Consequences for M4 (not carried out here)

- The cardinal layer can keep the sheaf reading too: `InjL`, `IsCardinalL`, `SuccCardL` are sheaf
  existentials over `L` with stable bodies, hence stable under `ds`; the six classical-decision sites
  become `byCasesˢ` with stable-resizing copies, and `nr` copies become `sr` copies of stable
  propositions.
- `sheafTruth` can stay as the internal reading of `L`; deleting it (M5) is a choice, not a need.

## 5. Implementation notes (added after the edits)

Where the pieces live:

| Name | Chapter | Assumption |
| --- | --- | --- |
| `stableUniform` | `FOL.ZFStructure` | none |
| `module Stable` (`Stable.𝒮ʟ`, `Stable._⊨_`, `Stable.⟦_⟧`) | `L.Constructible` | `Ω♯r` (chapter parameter) |
| `stableIsOrd` | `L.Stage` | none |
| `describeLeastOrd` (D5 on `LeastOrd`) | `L.Stage` | `ds` (argument) |
| `stableIsL`, `stable∃L` | `L.Stage` | `ds` (argument) |
| `stable∨`, `stable⊨` (consequence 1) | `L.ExistentialReflection` | `ds` (chapter parameter) |
| `transferSetOf`, `sameValue`, `agreeΔ₀` (consequence 3) | `L.Model` | `Ω♯r` |
| `agree` (consequence 2) | `L.Model` | `ds`, `Ω♯r` |
| `sheafModelL` (M4 bridge) | `L.GCH.Theorem` | `nr` through `NullResizing→Description` |

Differences from the brief's expectations, all recorded in the report:

- `answered` needs no decision at all; `pick` is `describeLeastOrd` with the stability of
  `AnswersWitness`. No V4-style decision from `sr` is used anywhere in M3.
- The stability at `L/FormulaReflection` is `stable⊨` (consumes `ds`), not free, because the
  internal reading of `L` stays the sheaf reading.
- `L.Axioms.Power` consumes `ds`: the copy of `isL v` is a stable-resizing copy, but `isL v` is
  stable only through the least stage (`stableIsL`), and the stages of the subsets are needed as
  data for the bound.
- `L.Choice.Transversal` separates the choice set with `hasSeparationL` (sheaf reading) and takes
  only the intersection from the model, which is now a stable-reading model.
- `L.GCH.Theorem` keeps `GCHStatement` for a sheaf-reading model, assembled locally from the axiom
  chapters, until M4 restates `GCHStatement`.
