# The description principle and Replacement in the stable reading

Status: 2026-10-12. Probes: [Description.agda](../probes/Description.agda),
[DescriptionV.agda](../probes/DescriptionV.agda),
[ReplacementGap.agda](../probes/ReplacementGap.agda),
[Replacement.agda](../probes/Replacement.agda),
[ImageShiftForms.agda](../probes/ImageShiftForms.agda). Background:
[stable-reading.md](stable-reading.md).

## The description principle

```agda
Description : Type (ℓ-suc (ℓ-suc ℓ))
Description = isSheaf (ℓ-suc ℓ) V♯
```

`isSheaf` is the book's sheaf condition (`Base.DoubleNegationSheaf`); the
level-`ℓ` instance `isSheaf ℓ V♯` holds with no assumption. `Description` raises
the test level to `ℓ-suc ℓ`. Equivalent forms [C, Description D1]:

1. the sheaf condition above;
2. gluing, `Sheaf⁺ V♯`: for an irrefutable `P : hProp (ℓ-suc ℓ)` and
   `h : ⟨ P ⟩ → V♯`, a set `x` with `x ≡ h p` for every `p`
   (`description→sheaf⁺`, `sheaf⁺→description`);
3. description, `Extraction V♯`: for a stable `φ : V♯ → Ω♯ (ℓ-suc ℓ)` with at
   most one solution and `¬¬∃ y. φ y`, a solution as data (`description→E`,
   `E→description`). A set described uniquely up to double negation exists.

Position [C, Description D2]: `nr → Description → sr` (`nr→description`,
`description→sr`). `Description ⇏ nr` holds in model K [E, see
[kripke-constant-small-universe.md](../models/kripke-constant-small-universe.md)].
It is a statement about the universe of sets, not about truth values, so it is
not a cell of the [resizing map](resizing-map.md).

Consequences on `V♯` [C]:

- extraction passes to every stable subclass (`E-subclass`, D3);
- the least element of a ¬¬-inhabited stable class of ordinals, as data
  (`LeastV.least`, D5); this is the shape of every least-witness search in the
  constructible hierarchy;
- Replacement in the stable reading for a presented set (`DescriptionV`, V3);
- stable questions decided into null goals from `sr` alone (V4), and the small
  copy of the stable constructible class from `sr` and `Ω♯r` (V5);
- `η : V♯ → Build V♯ (≡)` is an equivalence (`SheafifiedV`, F5).

## Replacement: the data form and the schema

`FOL.ZFModel.Replacement` has a data hypothesis: for every member `x` of `a`,
`isContr (Σ y. φ y x)`. In the sheaf reading this coincides with the internal
hypothesis, because `∥ Σ ∥♯[ ℓ ]` with uniqueness extracts into the level-`ℓ`
sheaf `V♯`. In the stable reading the two come apart:

- the data form holds on `V♯` with no assumption (`dataReplacement⁺`)
  [C, ImageShiftForms I2];
- the first-order schema with the internal hypothesis (`∀x∈a. ∃⁺! y. φ`, where
  `∃⁺ = ¬¬Σ`), `Replacement⁺`, is equivalent to `ImageShift` (`imageShift→replacement⁺`,
  `replacement⁺→imageShift`, `schema`) [C, ImageShiftForms I1].

```agda
ImageShift = (a₀ : V♯) (u : (x : V♯) → x ∈ᵗ a₀ → V⁺)
           → ((Σ[ b ∶ V♯ ] Family.Collects a₀ u b) → ⊥₀) → ⊥₀
```

Here `Family.Collects a₀ u b` says that the members of `b` are representatives of
exactly the values of `u`.

`ImageShift` is also equivalent to Replacement on the completion `V⁺`
(`imageShift→replacement`, `replacement→imageShift`) [C, Replacement]. So the
gap is the same on `V♯` and on `V⁺`: each value has a representative up to ¬¬,
and collecting them needs the representatives of all members at once.

## Principles around ImageShift

| Principle | Statement |
| --- | --- |
| `DNS♯` | for `X : Type ℓ` and `P : X → hProp (ℓ-suc ℓ)` with every `P x` null at `ℓ`: `(∀ x. ¬¬ P x) → ¬¬ ∀ x. P x` |
| `RepShift` | for `X : Type ℓ` and `v : X → V⁺`: ¬¬ a function choosing a representative of every `v i` |
| `Collection⁺` | ¬¬-Collection on `V♯` in the stable reading, without uniqueness |

Proved arrows [C]:

| Arrow | Lemma |
| --- | --- |
| `nr → DNS♯` | `nr→dns` (ReplacementGap R1) |
| `nr → Description` | `nr→description` |
| `Description → RepShift` | `description→repShift` |
| `DNS♯ → RepShift` | `dns♯→repShift` |
| `RepShift → ImageShift` | `repShift→imageShift` |
| `ImageShift ⟺ Replacement⁺` | I1 |
| `sr ∧ Collection⁺ → ImageShift` | `collection→imageShift` |
| `sr →` ImageShift for values inside one known set | `boundedShift` (I4) |
| `DNS♯ →` collection on `V⁺`; `DNS♯ ∧ sr →` Replacement on `V⁺` | ReplacementGap R2, R3 |

Separations [E, model K]: `Description ⇏ nr`, `Description ⇏ DNS♯`,
`ImageShift ⇏ DNS♯`. Model K′ adds `DNS♯ ∧ sr ∧ Ω♯r ∧ Description ⇏ nr`.

Open: whether `sr ∧ Ω♯r` gives `ImageShift` or `Description`, and whether
`ImageShift ∧ sr ∧ Ω♯r` gives `Description`; see
[open-questions.md](../open-questions.md).

## Where a derivation from `sr` and `Ω♯r` stops

Target: for `a₀ = sett X ix` and `φ_i` stable, unique and ¬¬-inhabited, produce ¬¬
a set of the values. Write `W_i = Σ y : V♯. φ_i y`, a proposition at level
`ℓ-suc ℓ` that is null at `ℓ` and irrefutable. Each attempt and its stopping point
[E unless marked]:

1. **Small copies of `W_i`.** A small copy would make `W_i` stable
   (`null→stableˢ`), the witness data and `b = sett X witness`; this is how `nr`
   works. `sr` copies `¬¬W_i`, which is `⊤`, not `W_i`.
2. **Codes for `Ω♯ (ℓ-suc ℓ)`.** Under `sr ∧ Ω♯r` the truth values are small
   (M4), so each described class is small-valued; a set with its members still
   needs separation inside a set that contains them, that is, a bound.
3. **The level-`ℓ` sheaf property of `V♯`.** Gluing accepts `P : hProp ℓ`; `W_i`
   lives at `ℓ-suc ℓ`, and a small irrefutable approximation of it is item 1.
   Gluing members first by ∈-induction fails because the family `W_i → V♯` is not a
   predicate on `V♯`.
4. **Descent from `V⁺`.** `V⁺` has free extraction, so each value exists there,
   but `sett` is not available on `V⁺`; pulling back along `η` is the original
   problem.
5. **Stable logic.** `classical` and `WLEM♯⁺` decide single stable propositions;
   `W_i` is not stable, and deciding `¬¬W_i` is trivial. No shift over `X`
   follows from decisions of single propositions.
6. **Bounded case** [C, `boundedShift`]: if all values are members of one
   `η B`, separation by `sr` inside `B` gives the collecting set as data. This is
   why stage-bounded constructions of `L` need no shift; only unbounded suprema
   (reflection, Scott's trick, rank suprema) need `ImageShift`.

So `sr` and `Ω♯r` speak about single propositions and the size of `Ω♯`, while
`ImageShift` is about a small family of unstable propositions with no common
bound. No internal bridge is known, and the natural models do not refute one
either (see the obstruction in
[kripke-constant-small-universe.md](../models/kripke-constant-small-universe.md)).

## Further remarks

- The record field and the schema. `FOL.ZFModel.Replacement` has an external
  `isContr` hypothesis. In the sheaf reading this equals the internal `∃!`,
  because extraction is free there, so the field is the schema. In the stable
  reading on `V♯` the field is the free data form, while the internal schema is
  `ImageShift`; under `Description` the two coincide again (`description→E`
  turns `∃⁺!` into `isContr`). So a ledger that reports the schema must read
  "Description" for Replacement in the stable reading, not "none" [C for the
  three facts, ImageShiftForms I1, I2 and Description D1].
- What `Description` gives for free and what it does not [E]: it yields small
  copies of `¬¬A` for every `ℓ`-null `A` (glue the decision of `A` into `V♯`
  and read `∅ ∈ s`), not of `A` itself; this is why `Description → sr` is
  easy and `Description → nr` is not expected (model K refutes it).
- Collection and ranks [E, not probed]: the converse `Replacement⁺ → Collection⁺`
  needs Scott's trick with ranks, which `V♯` has no rank function for in this
  tree (the prototype `V𝔅` has one, see [prototypes](../prototypes/README.md));
  expected to hold under `sr ∧ Ω♯r`. The ordinal form "the ordinals of `V♯`
  are ¬¬-regular for member-indexed families" is the same statement.
- `ImageShift → RepShift` is not proved and is expected to fail [E]:
  `ImageShift` produces a set of representatives, `RepShift` a function of
  representatives, and choosing the representative of each member inside the
  set is another ¬¬-unique existence over a small type (F6).
- Stage-bounded constructions survive without a shift [C, `boundedShift`]:
  when a stage `Lset α` bounds the values the collecting set is data from
  `sr`; only unbounded suprema need `ImageShift`. In the present `src`, the
  sites that iterate a ¬¬-unique choice over a small index are the stage
  sequence of `L.FormulaReflection`, the suprema of witness stages of
  `L.ExistentialReflection`, and the internal ω-recursions of the GCH chapters
  [E, by reading].
