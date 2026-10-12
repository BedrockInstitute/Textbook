# The description principle and Replacement in the stable reading

Status: 2026-10-12. Probes: [Description.agda](../probes/Description.agda),
[DescriptionV.agda](../probes/DescriptionV.agda),
[ReplacementGap.agda](../probes/ReplacementGap.agda),
[Replacement.agda](../probes/Replacement.agda),
[ImageShiftForms.agda](../probes/ImageShiftForms.agda),
[DataImageShift.agda](../probes/DataImageShift.agda),
[ImageShiftOnly.agda](../probes/ImageShiftOnly.agda). Background:
[stable-reading.md](stable-reading.md).

## The description principle

```agda
Description : Type (ℓ-suc (ℓ-suc ℓ))
Description = isSheaf (ℓ-suc ℓ) V♯
```

`isSheaf` is the book's sheaf condition (`Base.DoubleNegationSheaf`); the
level-`ℓ` instance `isSheaf ℓ V♯` holds with no assumption. `Description` raises
the test level to `ℓ-suc ℓ`. Equivalent forms [C, Description D1, and
DataImageShift F3b for the fourth]:

1. the sheaf condition above;
2. gluing, `Sheaf⁺ V♯`: for an irrefutable `P : hProp (ℓ-suc ℓ)` and
   `h : ⟨ P ⟩ → V♯`, a set `x` with `x ≡ h p` for every `p`
   (`description→sheaf⁺`, `sheaf⁺→description`);
3. description, `Extraction V♯`: for a stable `φ : V♯ → Ω♯ (ℓ-suc ℓ)` with at
   most one solution and `¬¬∃ y. φ y`, a solution as data (`description→E`,
   `E→description`). A set described uniquely up to double negation exists;
4. the data form of `ImageShift`, `DataImageShift`: every member-indexed family
   of `V⁺` elements has a collecting set as data
   (`description⟺dataImageShift`); see the next section but one.

Position [C]: `IrrefutableResizing → nr → Description → sr`
(`irrefutableResizing→nr`, DataImageShift F3a; `nr→description`,
`description→sr`, Description D2). `Description ⇏ nr` holds in model K, and K
also refutes `IrrefutableResizing`, so `Description` is strictly weaker than the
♭ invariance cell [E, see
[kripke-constant-small-universe.md](../models/kripke-constant-small-universe.md)].
`Description` is a statement about the universe of sets, not about truth
values, so it is not a cell of the [resizing map](resizing-map.md).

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

## ImageShift is the double negation of Description

```agda
Coll a₀ u      = Σ[ b ∶ V♯ ] Family.Collects a₀ u b
DataImageShift = (a₀ : V♯) (u : (x : V♯) → x ∈ᵗ a₀ → V⁺) → Coll a₀ u
```

Facts [C, DataImageShift]:

- `Coll a₀ u` is a proposition (`isPropColl`) of level `ℓ-suc (ℓ-suc ℓ)` that
  is null at `ℓ` (`nullColl`): `V♯` glues and the specification is stable.
- `ImageShift` is, by definition, the pointwise double negation of
  `DataImageShift` (`imageShift≡`, proved by `refl`).
- `Description ⟺ DataImageShift`, with no size atom
  (`description⟺dataImageShift`, F3b). The three steps:
  `description→dataImageShift` (`η` is surjective as data on a presentation, and
  `elimProp` passes through `glue` because `Coll` is null);
  `dataImageShift→sr` (the family on `{∅}` whose value is `{∅}` under a stable
  `A` and `∅` under `¬A` has a singleton collecting set `b` with
  `{∅} ∈ b ⟺ A`, and `∈-small` makes that small);
  `dataImageShift→description` (the ¬¬-singleton of the described set is a `V⁺`
  element, its collecting set is a singleton, and bounded extraction takes its
  member).
- Bounded extraction from `sr` alone (`boundedExtraction`, module `BoundedE`,
  F3c): a ¬¬-unique member of a given set satisfying a stable predicate exists
  as data. It is the general form of `boundedShift` (I4): small copies of the
  predicate on the index type of a presentation, then gluing of `V♯` along the
  small irrefutable truncation `∥ Σ i. Q₀ i ∥₁`. `Description` is unbounded
  extraction.
- The one-member family gives nothing (F3e): `ImageShift` at `{∅}` holds with no
  assumption (`imageShiftOne`), and the ¬¬-form of every `Description` instance
  is free (`description-irrefutable`).

So the question whether `ImageShift ∧ sr ∧ Ω♯r` gives `Description` (F3 in
[open-questions.md](../open-questions.md)) is exactly: are the irrefutable
ℓ-null propositions `Coll a₀ u` stable (`¬¬ Coll a₀ u → Coll a₀ u`), given that
every stable proposition one level up has a small copy and `Ω♯ ℓ` is small?
`nr` makes every ℓ-null proposition one level up stable (UniformCollapse U1),
and `Description` is that collapse restricted to the extraction propositions of
`V♯`. Neither `sr` nor `Ω♯r` speaks about the stability of a non-stable
proposition; this is the gap between `sr` and `nr`, located on one family of
propositions [E for the assessment].

This answers the question "is the internal Replacement schema strictly weaker
than the description principle?" as far as it is known: in the stable reading
on `V♯` the schema is `ImageShift` [C, I1] and `Description` is exactly its
data form [C, F3b]; strictly weaker without `sr` [E, model F]; with `sr` and
`Ω♯r` open, estimated strictly weaker at 85 % (F3).

## Principles around ImageShift

| Principle | Statement |
| --- | --- |
| `DNS♯` | for `X : Type ℓ` and `P : X → hProp (ℓ-suc ℓ)` with every `P x` null at `ℓ`: `(∀ x. ¬¬ P x) → ¬¬ ∀ x. P x` |
| `RepShift` | for `X : Type ℓ` and `v : X → V⁺`: ¬¬ a function choosing a representative of every `v i` |
| `RepShiftᵐ` | the member-indexed form: for `a₀ : V♯` and `u` on the members of `a₀`: ¬¬ a function choosing a representative of every `u x m` |
| `DataImageShift` | the data form of `ImageShift`, equivalent to `Description` |
| `Collection⁺` | ¬¬-Collection on `V♯` in the stable reading, without uniqueness |

Proved arrows [C]:

| Arrow | Lemma |
| --- | --- |
| `nr → DNS♯` | `nr→dns` (ReplacementGap R1) |
| `nr → Description` | `nr→description` |
| `IrrefutableResizing → nr`, `→ Description` | `irrefutableResizing→nr`, `irrefutableResizing→description`, and the direct gluing argument `irrefutableResizing→description′` (DataImageShift F3a) |
| `Description ⟺ DataImageShift` | `description⟺dataImageShift` (F3b) |
| `DataImageShift → sr` | `dataImageShift→sr` (F3b) |
| `Description → RepShift` | `description→repShift` |
| `DNS♯ → RepShift` | `dns♯→repShift` |
| `RepShift → ImageShift` | `repShift→imageShift` |
| `RepShiftᵐ → ImageShift` | `repShiftᵐ→imageShift` (F3d) |
| `sr ∧ ImageShift → RepShiftᵐ` | `imageShift→repShiftᵐ` (F3d) |
| `ImageShift ⟺ Replacement⁺` | I1 |
| `sr ∧ Collection⁺ → ImageShift` | `collection→imageShift` |
| `sr →` ImageShift for values inside one known set | `boundedShift` (I4) |
| `sr →` extraction of a ¬¬-unique member of a given set | `boundedExtraction` (F3c) |
| `DNS♯ →` collection on `V⁺`; `DNS♯ ∧ sr →` Replacement on `V⁺` | ReplacementGap R2, R3 |

So under `sr`, `ImageShift`, `RepShiftᵐ` and `Replacement⁺` are one principle.
`RepShiftᵐ` is still a ¬¬ statement, so it is no closer to `Description` than
`ImageShift`: `Description → RepShift` is one-way for the same reason (`η-surj`
as data is `Description` itself, SheafifiedV F5). The form of `RepShift` over an
arbitrary small index type is not settled (F6); its only consumer in the
probes, `repShift→imageShift`, uses it at presentation index types, where
`RepShiftᵐ` suffices.

Separations [E]:

- model K: `Description ⇏ nr`, `Description ⇏ IrrefutableResizing`,
  `Description ⇏ DNS♯`, `ImageShift ⇏ DNS♯`; model K′ adds
  `DNS♯ ∧ sr ∧ Ω♯r ∧ Description ⇏ nr`;
- model F: `ImageShift ∧ Ω♯r ⇏ Description`, `ImageShift ⇏ sr`,
  `RepShift ⇏ sr`, `DNS♯ ⇏ Description`, `DNS♯ ⇏ sr`.

Both are in
[kripke-constant-small-universe.md](../models/kripke-constant-small-universe.md).

Open: whether `sr ∧ Ω♯r` gives `ImageShift` or `Description`, and whether
`ImageShift ∧ sr ∧ Ω♯r` gives `Description`; see
[open-questions.md](../open-questions.md), F1 to F3.

## Where a derivation of ImageShift from `sr` and `Ω♯r` stops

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

## Where a derivation of Description from ImageShift stops

Target: from `ImageShift`, `sr` and `Ω♯r`, produce `Sheaf⁺ V♯` or
`Extraction V♯`. Each attempt stops at the passage `¬¬ Coll → Coll`
[E unless marked]:

1. **The described set as the image of a one-member family.** The ¬¬-singleton
   of the described set is a `V⁺` element, and the constant family on `{∅}` with
   that value is legitimate. `ImageShift` returns ¬¬ its collecting set, but
   this instance is free [C, `imageShiftOne`], as is the target's own ¬¬-form
   [C, `description-irrefutable`]. With the collecting set as data the same
   family proves `Description` [C, `dataImageShift→description`].
2. **Unions of images.** A union of collecting sets is a set of representatives
   of a union family; it changes the index set, never the ¬¬ in front. With
   `Ω♯r` the union of the singleton `{x}` is `x`, so `DataImageShift ∧ Ω♯r →
   Description` is immediate; the probe proves the `Ω♯r`-free version.
3. **∈-induction.** The target is an ℓ-null proposition, so `elimNull` over a
   candidate set can prove statements about it, and "is `b` the described set"
   is a stable question decidable into null goals from `sr` (DescriptionV V4).
   But the conclusion of such a decision is again a null statement about `b`,
   never the existence of `b` as data.
4. **`RepShift` as an intermediate.** Under `sr`, `ImageShift ⟺ RepShiftᵐ`
   [C, F3d], and `RepShiftᵐ` is again a ¬¬ statement.
5. **`sr` through `WLEM♯⁺`.** `sr ⟺ WLEM♯⁺` ([ExcludedMiddleOneLevelUp.agda](../probes/ExcludedMiddleOneLevelUp.agda)). `Coll a₀ u` is null and
   irrefutable, so its weak decision is trivially the right disjunct. `Ω♯r`
   codes the stable truth values (AtomMap M4), and `Coll` is not one.
6. **The exact gap.** By F3b the question is the stability of the ℓ-null
   propositions `Coll a₀ u`. No argument makes an irrefutable ℓ-null proposition
   stable from the irrefutability of other ones; this is the shape that
   `UniformCollapse` and model K refute at the uniform level.

`ImageShift` says that a bound for the family of described sets exists ¬¬; the
missing step is always the same bound as data.

## The ImageShift-only route (question G)

Question: can the three milestones be stated and proved in orthodox internal
form from `(sr)(Ω♯r)(ImageShift)` alone, never assuming `Description`?

What the stable reading already gives, for the orthodox record restated over the
truth-value object with every axiom an internal satisfaction (Replacement with
the internal `∃!` hypothesis):

| Axiom (orthodox, stable reading) | Consumes | Evidence |
| --- | --- | --- |
| extensionality, foundation, empty, pairing, infinity | none | [C for `ext⁺`, `empty⁺`, `pairing⁺` (StableTruth) and the carrier's `foundationV` (DescriptionV); E for infinity]; the `∃⁺` conclusions follow from the data forms |
| union, power | `Ω♯r` | [C, `union⁺`, `power⁺`, StableTruth] |
| separation for every formula | `sr` | [C, `separation⁺`]; tight, `predSeparation→sr` [C] |
| replacement (internal hypothesis and conclusion) | `ImageShift` | [C, `schema`, ImageShiftForms I1]; it is the schema |
| choice, transversal form | `sr`, `Ω♯r`, a definable well-order | [E]: the transversal `{y ∈ ⋃a ∣ ∃⁺ x ∈ a. y is least in x}` by `separation⁺`, with "least" existing `∃⁺` by G1 |

The decisive internal patterns check [C, ImageShiftOnly]:

- (G1) the internal least-ordinal principle holds with no assumption: a
  ¬¬-inhabited stable class of ordinals ¬¬-has a least member
  (`LeastInternal.leastOrd⁺`), with the instance for the book's ordinals under
  `Ω♯r` (module `LeastL`, trichotomy from `L.Ordinal.Linear`). As data the least
  member needs `Description` (Description D5).
- (G2) the internal reflection step follows from `ImageShift`: the set of least
  answering ordinals of the members of a set exists in the `∃⁺` sense
  (`Reflect.collectLeast`); nothing is extracted.
- (G3) in the sheaf reading the orthodox record specializes to the present one
  for free: an internal `∃!` hypothesis gives the record's `isContr` hypothesis
  (`Orthodox.orthodox→data`), and an internal `∃ b. ∀ x. x ∈ b ⇔ Q x` gives
  `isContr (SetOf Q)` (`Orthodox.orthodox→setOf`), both by the free extraction
  on the ℓ-sheaf `V♯`. The converse directions are trivial [E]. For the
  structure of `L` the same argument applies because `Σ x. isL x` is an ℓ-sheaf
  (`L.Constructible`) [E, by reading].

Census of the data needs of the present `L` development [E, a reading of the
sources: the chapters of `src/L` without an `nr` parameter, and the chapters
that take `nr` only to pass it on]. Every `nr` site is "a small copy of an
ℓ-null proposition"; in the stable reading the proposition is replaced by its
stable ¬¬ version and `sr` supplies the copy. What is lost is not the copy but
the free extraction: a sheaf-mere `∥ Σ ∥♯` extracts into data on `V♯` at no
cost, a `¬¬ Σ` does not. Six sites consume a least witness or a least stage as
data (the first in `L.ExistentialReflection`, the others in the chapters of the
same names under `L.GCH`):

| Site | What it needs as data | Under route G |
| --- | --- | --- |
| `ExistentialReflection.pick` | the least answering stage, fed into `Ladder` (`G : ℕ → V♯`) and the iteration `FormulaReflection.Mk.Lad` along ℕ | the ambient ladder needs `DNS♯` at `X = ℕ`, refuted in model K; the alternative is an internal ω-recursion (the shape of `L.GCH.OmegaRecursion.Iterate`) with the reflecting stage existing `∃⁺`, a re-proof of reflection |
| `HullCounting.ls` | the least stage containing an injection code, per `n`, fed into `hullStep n` and `counted n` | the same ℕ-ladder shape, the same remedy and cost |
| `LeastWitnessMap.LW` | the least witness under the canonical order of a stage, building the definable map `Dmap` whose graph `hasReplacementL` collects | the graph exists `∃⁺` directly (the shape of G2); the data form of `Dmap` disappears and every consumer must accept an `∃⁺` graph |
| `Assembly.least` | the least cardinal above `κ` among the members of a successor | converts mechanically (G1 and decisions from `sr`) if its consumers accept `∃⁺` |
| `CardinalRepresentative.least` | the least ordinal into which `α` injects | converts mechanically, as above |
| `BelowSuccessorCardinal` | the case split on `Ex` | converts mechanically, as above |

Two further points of the census [E]: the classical decisions `byCases nr`
become decisions of stable propositions by `sr` (DescriptionV V4) into stable
goals, and a null non-stable goal is no longer reachable from a ¬¬ hypothesis;
and the carrier `Σ x. isL x` keeps `stage` as data only while `isL` stays the
sheaf-mere class, otherwise either the record's quantifiers range over the
stable class `isL₀` (where `stage` exists only `∃⁺`) or the conclusions are
accepted with `¬¬ isL b`. Both are consistent with the orthodox internal form;
neither is the present record. The stability of satisfaction is free, since
`⊨⁺` is `Ω⁺`-valued.

Verdict [E]:

- The three milestones in orthodox internal form can in principle be proved
  from `(sr)(Ω♯r)(ImageShift)` without `Description`, 65 %: in the stable
  reading the internal theory of `V♯` is classical ZF whose Replacement schema
  is `ImageShift` [C, I1], `L` is definable in it, and the decisive patterns
  check (G1, G2). The risk is the amount of ambient machinery (coding, Mostowski
  collapse, hull condensation) that must be restated internally once the
  witnesses live inside `∃⁺`.
- The present development cannot be carried by that route as a parameter swap
  (high confidence): the sites above feed ambient ℕ-ladders and a data-form
  definable map, and each conversion is a re-proof.
- Main obstruction: ambient recursion (along ℕ in reflection and hull counting,
  along the canonical order in least-witness maps) over steps that exist only
  ¬¬, which needs `DNS♯` at ℕ. `ImageShift` collects a ¬¬-unique family into a
  ¬¬ set (G2); it never hands the recursor a value. `Description` is exactly
  "the ¬¬-unique value is a value" (D1), and F3b shows that no weaker principle
  of the ImageShift kind replaces it. This is why the design keeps
  `Description`.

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
- Stage-bounded constructions survive without a shift [C, `boundedShift`]:
  when a stage `Lset α` bounds the values the collecting set is data from
  `sr`; only unbounded suprema need `ImageShift`. In the present `src`, the
  sites that iterate a ¬¬-unique choice over a small index are the stage
  sequence of `L.FormulaReflection`, the suprema of witness stages of
  `L.ExistentialReflection`, and the internal ω-recursions of the GCH chapters
  [E, by reading].
