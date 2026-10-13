# Presentations, Union and Ω♯-resizing

Status: 2026-10-12. Probes: [UnionJP.agda](../probes/UnionJP.agda),
[Fail-PiCommute.agda](../probes/Fail-PiCommute.agda),
[SheafBool.agda](../probes/SheafBool.agda). The results were first checked on
2026-10-08 (probes `PresentationNeedsResizing`, `MerePresentation`,
`SharpPresentation`, `UnionJP` of the resizing investigation) and ported to the
current names on 2026-10-12.

## Background now taught by the book

These are no longer findings; they are the chapters the findings below build on.

- `V♯` is locally small with no assumption: equality and membership have small
  truth values (`V.Hierarchy.locallySmall`, `∈-small`), every set is merely
  presented as a `sett` (`presented`), and a set can be separated by any
  small-valued condition (`separate₀`).
- The weak model `V⊨ZF₀` (`V.Model`) holds with no assumption: extensionality,
  foundation, empty set, pairing, separation by small conditions and by `Δ₀`
  formulas (`Δ₀-small`), replacement in its data form, and infinity.
- The presentation theorem (`V.Model.presentation`): every set has an
  essentially small type of members exactly when `Ω♯Resizing ℓ` holds. The
  members of `{∅, {∅}}` form a type equivalent to `Ω♯ ℓ` (`Mem-two≃Ω♯`).
- The ledger: union and power set consume `Ω♯r`; separation for every formula
  consumes `nr` (`V.Model.liftV`, `FOL.ZFModel.ZFLift`).

## Union is a collection principle, not a size principle

For `V♯`, with no assumption [C, UnionJP]:

| Statement | Meaning |
| --- | --- |
| `Union` | the book's `hasUnion` for `𝒮̃ᵥ`: every set has a union |
| `JP` | every small family `f : X → V♯` has a sheaf-mere joint presentation, `∥ (i : X) → Presentation (f i) ∥♯[ ℓ ]` |
| `BP` | every small family of sets is sheaf-merely bounded by one set |

| Result | Lemma |
| --- | --- |
| `Union ⟺ JP ⟺ BP` | `JP→Union`, `Union→BP`, `BP→JP` (a presented bound plus the small membership codes presents every member as a subfamily, with no choice) |
| Union of a set is Union of its family | `famClass≡` |
| a sheaf-mere realizer of "has a union" is a realizer | `fromMere` (extraction into the sheaf `V♯`) |
| `Ω♯r → JP`, `Ω♯r → Union` | the canonical presentation `⟪ v ⟫` |
| `AC♯ (sheaf choice over every small index type) → JP` | `AC♯→JP` |
| `AC♯` is free over small propositions, `⊤`, `⊥`, and closed under `⊎` and `Σ` | `AC♯-prop`, `AC♯-⊤`, `AC♯-⊥`, `AC♯-⊎`, `AC♯-Σ` |
| `AC♯ X → DNS X` (the double-negation shift over `X`) | `AC♯→DNS` |

Unions that exist with no assumption [C]: every bounded family, every set of
subsets of a fixed set, every transitive set (in particular every ordinal),
every subset of a set that has a union, every set of members of `{∅, {∅}}`,
and every set indexed by a proposition or by a two-element type
(`boundedUnion`, `unionOfSubsets`, `transitiveUnion`, `subsetUnion`,
`unionTwo`, `unionWithinTwo`, `unionProp`, `unionBool`). So no coding of
`Ω♯ ℓ` through the members of `{∅, {∅}}` can force resizing from Union.

The pointwise mere presentations of a family are not a joint presentation:
`∥_∥♯` does not commute with `Π` over the index type (`Fail-PiCommute`, the
compiler rejects the identification) [C]. This is the gap that `JP` fills.

## The exact gap to Ω♯-resizing

`Ω♯-resizing` is the existence of sheaf index types [C, UnionJP]:

- a small sheaf set with two distinct points makes `Ω♯ ℓ` a retract of it,
  hence essentially small (`twoPointSheaf→Ω♯Resizing`, through `retractSmall`;
  the sheaf form of the retract argument of de Jong and Escardó, LMCS 19(2)
  2023, Theorem 4.23 [L]);
- `Ω♯Resizing ℓ ⟺ ∥ MonicSheafPres two ∥♯ ⟺ ∀ v. MonicSheafPres v`
  (`monicTwo→Ω♯Resizing`, `Ω♯Resizing→monic`): Ω♯-resizing is exactly a monic
  presentation of `{∅, {∅}}`, equivalently of every set, by a small sheaf set;
- `{∅, {∅}}` already has a monic presentation by the plain small type
  `⊤ ⊎ ⊤`, with no assumption.

So Union asks for joint presentations by plain small index types, and
Ω♯-resizing asks that the index types can be chosen to be sheaves. "Ω♯ ℓ is
essentially small" is itself a null proposition, so its sheaf-existential form
is the principle (`nullΩ♯Resizing`) [C, SheafBool]. `Bool` itself is an
`ℓ`-sheaf only under weak excluded middle at `ℓ` (`isSheafBool→WLEM`)
[C, SheafBool]; its sheafification is `Bool♯ ≃ Ω♯ ℓ` [C, [SheafifiedBooleans.agda](../probes/SheafifiedBooleans.agda)].

## Assessment

| Claim | Assessment | Reason |
| --- | --- | --- |
| `Union → Ω♯r` | not derivable [E] | a proof would build a small sheaf set with two separated points out of choices of plain index types; `JP` gives no control over the index types, and sheafifying a small type is large (`Bool♯ ≃ Ω♯ ℓ`) |
| Union provable with no assumption | not provable [E] | candidate model: Swan's cubical sets under Brouwer's principle, where collection and fullness fail (HoTTEST 2019 slides) [L]; a continuity argument against `JP` over `ℕ` is plausible, not carried out |
| Union without `Ω♯r` consistent | conjecture [E], lower confidence | needs a univalent model with type-theoretic choice (Aczel or setoid style, where `JP` should hold and `Ω♯` is big); no construction known that validates both the needed choice and the HITs |
| `JP` strictly weaker than `AC♯` | conjecture [E] | `AC♯` over `ℕ` contains `DNS` over `ℕ`, which fails in Kleene realizability (standard, cited from memory); in realizability models over a classical metatheory `Ω¬¬` is plausibly small, so `JP` would hold while `AC♯` fails |

Models built in a classical metatheory with Grothendieck universes validate
propositional resizing, hence `Ω♯r`, hence Union; a separation needs a
predicative or constructive metatheory. See
[open-questions.md](../open-questions.md), F10.

## Placement in the literature [L]

- Swan, Choice, collection and covering in cubical sets (HoTTEST, 2019-11-06):
  "fullness follows from AC(E)" and "from propositional resizing"; collection
  principles keep the failure of choice from causing size issues. `JP` has
  exactly this shape for `V♯`.
- Gylterud, From multisets to sets in homotopy type theory, JSL 83 (2018),
  sections 6 and 7: in `V⁰` and in the HoTT book's `V`, Union needs no choice,
  because the union is the image of `Σ a. f a`, an image is a set quotient, and
  every set has a canonical monic small presentation. In `V♯` the canonical
  object is the ¬¬-closure of the image, a sheafification, big unless `Ω♯ ℓ`
  is small. Gylterud's collection principle for a universe (Def. 7.3) is the
  extra principle for Strong Collection; `BP` is its one-level analogue.
- Gambino, Heyting-valued interpretations for constructive set theory, APAL
  137 (2006), Prop. 3.8: the names model has Union because a name is its own
  presentation, a set-indexed function. `V♯` is the quotient that forgets the
  name, and `JP` is the ability to recover names sheaf-locally, jointly for
  small families. Set-presentability of the ¬¬-topology (Def. 2.20, Thm. 4.3)
  asks for a small weakly initial family of dense propositions, a WISC-shaped
  statement; no implication between it and `JP` or `Ω♯r` is visible
  (conjecture [E]: a different principle).
- de Jong and Escardó, On small types in univalent foundations, LMCS 19(2)
  2023: Ω¬¬-resizing (Def. 2.4(iii)) is `Ω♯Resizing`; weak excluded middle
  implies it (Prop. 2.7(ii), `WLEM→Ω♯Resizing` in src).

## The tier table of 2026-10-08

Recorded as the design study found it; the book now proves it as the ledger
of `V.Model` and `FOL.ZFModel`, with the tiers as records.

| Tier | Assumption | Theory of `V♯` in the sheaf reading |
| --- | --- | --- |
| T₀ | none | extensionality, ∈-induction, empty set, pairing, infinity, `Δ₀`-separation (all `Δ₀` formulas, including variable bounds), separation by small conditions, replacement (the book's data form) |
| T₁ᵃ | `Ω♯r` | T₀ plus union and power set |
| T₁ᵇ | `nr` | T₀ plus separation for every formula and internal excluded middle at `ℓ+1` |
| T₂ | `Ω♯r ∧ nr` | ZF, the book's `isZFModel` |

Two facts behind it [C, now in src]: mere presentations are free, so a null
goal may assume a literal `sett X ix` (this is why replacement in its data form
and `Δ₀`-separation are in T₀, while union and power set, which need a function
out of the members of every set, are not); and `Ω♯r` and `nr` lift
independently (`Ω♯r` gives union and power set, `nr` gives full separation by a
recursion that uses no presentation at all).

Compared with Gambino's `V^(¬¬)` over CZF⁻ [L], which validates CZF⁻ + REM
(extensionality, pairing, union, infinity, restricted separation, strong
collection, set induction, restricted excluded middle, Thm. 3.15(i) and
Lemma 4.1), T₀ is weaker on exactly one axiom, Union, and the reason is the
carrier: every published ¬¬-model is built on names (hereditarily set-indexed
trees, equality valued in the Heyting algebra), never on a sheafified HIT whose
identity type is the equality. Gambino's model also keeps Strong Collection
only because its metatheory has it; with truncated existentials the same proof
needs a double-negation shift, which Cubical Agda does not prove. Both models
necessarily lack Exponentiation and Subset Collection: CZF + REM is above
KP(𝒫) (Rathjen 2012) [L], so a ¬¬-model with Exponentiation would be
impredicative. See [predicative-constructible.md](predicative-constructible.md)
for the names route.
