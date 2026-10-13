# The map of resizing principles

Status: 2026-10-13. Probes: [AtomMap.agda](../probes/AtomMap.agda),
[DataImageShift.agda](../probes/DataImageShift.agda) (F3a). Definitions
referred to below are in `src/Base/Resizing.lagda.md` and
`src/Base/InternalClassical.lagda.md` unless a probe is named. The material
that left the book in wave M5a of the route-2 migration (2026-10-13; last
typechecked in `src` at `170b61b0`) is kept in the probes [OuterPart.agda](../probes/OuterPart.agda) (`split`,
`Ω♭`, `hProp≃ΣΩ♭`, `CoveredResizing`, `Ω♭Resizing`), [LiftFactorization.agda](../probes/LiftFactorization.agda) (`↑⁺`,
`Ω⁺♯→Ω♯⁺` and their equivalences) and [ExcludedMiddleOneLevelUp.agda](../probes/ExcludedMiddleOneLevelUp.agda) (`LEM♯⁺`, `WLEM♯⁺`, `Classical`
and their equivalences); citations below name them. The book's present map is
the grid of `Base.Resizing` (three questions, two rows, the middle column
`PropResizing`, `NullResizing`, `Description`, `StableResizing`).

## Two topologies

A proposition `A : hProp (ℓ-suc ℓ)` can be tested for ¬¬-closure against the
irrefutable propositions of level `ℓ` or of its own level `ℓ-suc ℓ`.

- `NullResizing ℓ` (`nr`) and `CoveredResizing ℓ` use the level-`ℓ` test
  (`isNull ℓ`, `∥_∥♯[ ℓ ]`), the truth values `Ω♯⁺ ℓ`.
- `StableResizing ℓ` (`sr`), `Ω♯Resizing ℓ` (`Ω♯r`) and `Ω♭Resizing ℓ` use each
  level's own test, the truth values `Ω♯ ℓ` and `Ω♭ ℓ` at every level.

[C by the definitions.] Mixing the two is why the book's five-atom map has a cell
shared by `nr` and `sr`.

## The 2x2 map, one topology per level

Rows are the two questions Voevodsky asks of a universe of truth values:
invariance (the lift from `ℓ` to `ℓ-suc ℓ` is an equivalence) and smallness
(the type is essentially small). Columns are the two parts of `split`
([OuterPart.agda](../probes/OuterPart.agda)): the inner part `¬¬A : Ω♯` and the outer part
`(¬¬A ⇒ A) : Ω♭`.

| | ♯ (inner parts, `Ω♯ ℓ`) | ♭ (outer parts, `Ω♭ ℓ`) |
| --- | --- | --- |
| invariance | `StableResizing ℓ` ⟺ `isEquiv liftΩ♯` [C, in src] | `IrrefutableResizing` ⟺ `Ω♭Invariance` [C, M1] ⟺ `PropResizing` [C, F3a] |
| smallness | `Ω♯Resizing ℓ` | `Ω♭Resizing ℓ` |

`IrrefutableResizing = (P : hProp (ℓ-suc ℓ)) → isIrrefutable P → hasSize ℓ P`.

The ♭ invariance cell is propositional resizing one level up
(`irrefutableResizing→propResizing`) [C, DataImageShift F3a]: for
`A : hProp (ℓ-suc ℓ)` the decision `A ⊎ ¬A` is a proposition (the summands
exclude each other) and is irrefutable, so it has a small copy `Q`; then `A` is
the fibre of "is `inl`" over `Q`, `Σ (q : Q). isInl (e⁻¹ q)`, a proposition of
level `ℓ`. The converse is `PropResizing→IrrefutableResizing` [C, M2]. So the
♭ invariance cell is not independent of the ♯ one: it implies `sr`, `nr` and
`Description` (`PropResizing→StableResizing`, `irrefutableResizing→nr`,
`irrefutableResizing→description`) [C], and it implies `CoveredResizing`
(`IrrefutableResizing→CoveredResizing`) [C, M1]. This is the pattern of
`second-forces-first` in the next section, one step higher: resizing the outer,
irrefutable parts forces everything, as double-negation elimination forces
excluded middle.

`CoveredResizing` does not imply `IrrefutableResizing` [E, model K]: `LEM ℓ₀`
holds in K and gives `CoveredResizing` (`LEM→CoveredResizing` in
[OuterPart.agda](../probes/OuterPart.agda)) [C for the lemma], while `nr` fails there, hence
`IrrefutableResizing` fails. So `CoveredResizing ⇏ PropResizing`, and also
`CoveredResizing ⇏ nr`; see
[kripke-constant-small-universe.md](../models/kripke-constant-small-universe.md).

What remains of the 2x2 picture:

- The smallness row, `Ω♯r` and `Ω♭r`, stands as two cells, as before.
- The invariance row is a chain, not two independent cells:
  `IrrefutableResizing ⟺ PropResizing → nr → sr` [C], where the last step is
  strict [E, model K], and `Description` sits between `nr` and `sr`.
  `IrrefutableResizing` is the top of the row. `CoveredResizing` is the
  complement of `nr` inside it: propositional resizing is `nr` together with
  `CoveredResizing` [E, stated in the prose of `Base.Resizing` until
  `170b61b0`, not proved there], and `CoveredResizing` alone gives neither `nr` nor the top [E, K].

Joins, the composite principles of the literature as conjunctions of cells:

| Principle | Smallness of | Cells | Evidence |
| --- | --- | --- | --- |
| propositional resizing | each proposition one level up | `IrrefutableResizing` alone | [C, M2: `PropResizing→IrrefutableResizing`; F3a: `irrefutableResizing→propResizing`]. M2 (`StableResizing×IrrefutableResizing→PropResizing`) is correct but its conjunct `sr` is redundant; the former book's decomposition is `nr` with `CoveredResizing` [E, prose of `Base.Resizing` until `170b61b0`] |
| Ω-resizing | `hProp ℓ` | `Ω♯r`, `Ω♭r`; also `Ω♭r` alone | [C, M5 both directions; `Ω♭Resizing↔ΩResizing` in RowDecomposition] |
| Ω⁺♯-resizing | `Ω♯ (ℓ-suc ℓ)` | `sr`, `Ω♯r` | [C, M4: `Ω⁺♯Resizing→StableResizing`, `Ω⁺♯Resizing→Ω♯Resizing`, `StableResizing×Ω♯Resizing→Ω⁺♯Resizing`] |
| Ω⁺-resizing | `hProp (ℓ-suc ℓ)` | all four, of which `sr` is redundant given `IrrefutableResizing` | [E: `hProp≃ΣΩ♭` one level up, M4 for the base and `IrrefutableResizing` with `Ω♭r` for the fibres; C for the redundancy of `sr`, F3a] |
| Ω♯⁺-resizing | `Ω♯⁺ ℓ`, the sheaf truth values one level up | `nr`, `Ω♯r` | [C, [SharpPlusResizing.agda](../probes/SharpPlusResizing.agda): `Ω♯⁺Resizing→NullResizing` by the code of `⊤̃`, `Ω♯⁺Resizing→Ω♯Resizing` through `↑⁺`, `NullResizing×Ω♯Resizing→Ω♯⁺Resizing`]; the book states this join in prose only |

Correspondence with de Jong and Escardó, *On small types in univalent
foundations*, LMCS 19(2), 2023 [L]: their propositional resizing is the first
row of the joins, that is the ♭ invariance cell, their Ω-resizing is Ω⁺-resizing
here, their Ω¬¬-resizing is the ♯ smallness cell. Their result that weak
excluded middle gives Ω¬¬-resizing is `WLEM→Ω♯Resizing` in `Base.Resizing`.

The ♯ column is one principle, "the stable propositions one level up are
essentially small" (Ω⁺♯-resizing), which splits into `sr` and `Ω♯r` [C, M4].

## Null resizing as a factorization condition

The lift `↑⁺ : Ω♯ ℓ → Ω♯⁺ ℓ` factors as `Ω⁺♯→Ω♯⁺ ∘ liftΩ♯` (`factor`) [C, M3].

| Map | Is an equivalence iff | Evidence |
| --- | --- | --- |
| `liftΩ♯ : Ω♯ ℓ → Ω♯ (ℓ-suc ℓ)` | `sr` | `first-step` [C] |
| `Ω⁺♯→Ω♯⁺ : Ω♯ (ℓ-suc ℓ) → Ω♯⁺ ℓ` (an embedding) | `nr` | `second-step` [C] |
| `↑⁺`, the composite | `nr` | `composite` [C] |

The second step alone forces the first (`second-forces-first`) [C]: if every
level-`ℓ` null proposition one level up is stable at its own level, the
irrefutable decision `Q ∨̃ ¬̃ Q` holds, which is `LEM♯⁺`, which is `nr`
(`isEquivΩ⁺♯→Ω♯⁺→NullResizing` in [LiftFactorization.agda](../probes/LiftFactorization.agda)). This is
the precise form of "there is no complement X with `sr` and X equivalent to
`nr`": the complement that `split` suggests, resizing of the outer parts of
`Ω♯⁺`, is equivalent to ¬¬-stability of `Ω♯⁺`, which is `nr` itself, just as
double-negation elimination alone gives excluded middle. A general statement
that no weaker complement exists is not claimed; trivial complements such as
`sr → nr` always exist.

The readings by internal excluded middle in the sheaf reading ([ExcludedMiddleOneLevelUp.agda](../probes/ExcludedMiddleOneLevelUp.agda)):
`NullResizing ⟺ LEM♯⁺`, `StableResizing ⟺ WLEM♯⁺`.

## Related facts around the atoms

- Internal resizing is not weaker than null resizing [C,
  [InternalResizing.agda](../probes/InternalResizing.agda)]: the internal
  statement "every `P : Ω♯⁺ ℓ` is, in the sheaf existential, equivalent to some
  `Q : Ω♯ ℓ`" (`NullResizing♯`) is a null proposition, follows from `LEM♯⁺`,
  and extracts to `nr` because `Ω♯ ℓ` is a sheaf and the small copy is unique.
  The cycle `LEM♯⁺ ↔ NullResizing` is in [ExcludedMiddleOneLevelUp.agda](../probes/ExcludedMiddleOneLevelUp.agda); the book states neither form.
- `Ω♯r` is a null proposition, so its sheaf-existential form is itself
  (`nullΩ♯Resizing`) [C, [SheafBool.agda](../probes/SheafBool.agda)].
- `Bool` is an `ℓ`-sheaf only under `WLEM ℓ` (`isSheafBool→WLEM`) [C,
  SheafBool]; its sheafification is `Bool♯ ≃ Ω♯ ℓ` [C, [SheafifiedBooleans.agda](../probes/SheafifiedBooleans.agda)], small exactly
  under `Ω♯r`.
- `Ω♯r` is "every set has a small type of members" and "`{∅,{∅}}` has a monic
  presentation by a small sheaf set"; see
  [presentations-and-union.md](presentations-and-union.md).

## The outer part absorbs the whole

Probe: [RowDecomposition.agda](../probes/RowDecomposition.agda) [C]. Read the grid with three rows:
all propositions, the inner part (stable propositions, `Ω♯`) and the outer part (irrefutable
propositions, `Ω♭`), and three columns: excluded middle, pointwise resizing, smallness.

| Column | All propositions ⟺ inner × outer | Outer alone gives all |
| --- | --- | --- |
| excluded middle | `LEM ℓ ⟺ WLEM ℓ × DNE ℓ` (`LEM↔WLEM×DNE`) | `DNE→LEM` |
| pointwise resizing | `PropResizing ⟺ StableResizing ℓ × IrrefutableResizing` | `IrrefutableResizing→PropResizing` |
| smallness | `ΩResizing ⟺ Ω♯Resizing ℓ × Ω♭Resizing ℓ` | `Ω♭Resizing→ΩResizing` |

`DNE ℓ` says that every irrefutable proposition holds (equivalently, `Ω♭ ℓ` is trivial). In each
column the outer factor alone already gives the top, by the same device: the decision `P ⊎ ¬P` is
an irrefutable proposition from which `P` is recovered as the fibre of "is the left summand". For
smallness, `hProp ℓ` is a retract of `Σ[ D ∶ Ω♭ ℓ ] (⟨ D ⟩ → Bool)` (`φ`, `ψ`, `ψφ`), hence its
fixed-point subtype (`hProp≃Fix`), which is small when `Ω♭ ℓ` is. So the row "all propositions" is
equivalent to the row "outer part", and the inner row is the only row strictly below it in each
column, if it is strictly below at all: `WLEM ⇏ LEM` is standard [L]; `sr ⇏ PropResizing` holds in
model K [E]; `Ω♯r ⇏ ΩResizing` is open (models K and F satisfy `LEM ℓ₀`, hence both).

## Independence of the cells

The invariance cells are not independent: the ♭ one implies the ♯ one [C, F3a].
No other independence is proved; each needs a model in which the resizing
principles that hold are not all forced by a classical small level.
Assessments:

| Claim | Assessment | Reason |
| --- | --- | --- |
| `sr ⇏ Ω♯r` | not provable, 70 % | no argument from copies of single propositions to a small type of them |
| `Ω♯r ⇏ sr` | holds [E] | model F: `LEM ℓ₀`, hence `Ω♯r`, holds and `sr` fails; see [kripke-constant-small-universe.md](../models/kripke-constant-small-universe.md) |
| ♯ column ⇏ ♭ column | holds for the invariance cell [E] | model K has `sr` and `Ω♯r` and refutes `IrrefutableResizing` (it refutes `nr`, which the cell implies [C, F3a]) |
| ♭ column ⇏ ♯ column | refuted in both rows [C] | `IrrefutableResizing → sr` (F3a with `PropResizing→StableResizing`); `Ω♭Resizing → Ω♯Resizing` (`Ω♭Resizing→Ω♯Resizing`, RowDecomposition) |
| `LEM (ℓ-suc ℓ)` ⟹ all four | holds | [E; `LEM→Ω♭Resizing`, `LEM→CoveredResizing` in [OuterPart.agda](../probes/OuterPart.agda); `LEM→PropResizing`, `LEM→ΩResizing` in `Base.Resizing`] |
| `sr ∧ Ω♯r ⇏ nr`, and `WLEM` at every level `⇏ nr` | holds [E] | model K: `WLEM` at all levels, `sr`, `Ω♯r` and `¬nr`; see [kripke-constant-small-universe.md](../models/kripke-constant-small-universe.md). This settles the 2026-10-09 questions "does `WLEM` give `nr`, `Ω♯⁺`-resizing or propositional resizing" negatively |
| the atoms imply neither `WLEM` nor `LEM` | holds, 85 % [E] | the sheaf topos on the real line has a small subobject classifier and refutes De Morgan's law; see [sheaf-toposes.md](../models/sheaf-toposes.md) for the reservation |
| propositional resizing ⟹ Ω-resizing (de Jong and Escardó's question) | not provable, 75 % [E] | pointwise resizing does not produce a small type representing the universe of propositions; the literature reaches smallness only one universe up (Prop. 2.5 [L]); see [open-questions.md](../open-questions.md), F7 |
