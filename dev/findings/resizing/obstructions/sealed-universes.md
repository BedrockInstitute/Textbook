# Sealed universes: impredicativity cannot be sealed the way classical logic is

Status: 2026-10-13. Probe: [SealedUniverse.agda](../probes/SealedUniverse.agda)
(`--safe`, checked against the staged source of `research/resizing` at `6d5d5ace`
with `probes/check.sh`). Marks as in [../README.md](../README.md): [C] checked,
[E] estimate or argument, [L] literature.

## The question

Classical logic is sealed inside the ¬¬-sheaves: the book reads its models in the
stable truth values `Ω♯`, where excluded middle holds with no assumption
(`Base.InternalClassical`). Can an impredicative universe of propositions be
sealed in the same way, inside some construction of predicative Cubical Agda, so
that impredicative mathematics is done with no axiom and no parameter?

## Verdict

No, for every sealing that keeps absurdity absurd, and the reason is exact:

1. **Every sealed universe is the atom.** A subuniverse `U ⊆ hProp ℓ` that contains
   `⊥` and is closed under `Π` over small families (the modal propositions of
   every reflective subuniverse with `⊥` modal are such a universe, the stable
   propositions in particular) is essentially small exactly when `Ω♯Resizing ℓ`
   holds [C, `Ω♯Resizing↔sealed`]. The stable universe is the least sealed
   universe (`stable∈U`), so sealing can only enlarge what has to be made small.
2. **The atoms are impredicativity proper.** Under `StableResizing ℓ`, and
   separately under `Ω♯Resizing ℓ`, the stable truth values `Ω♯ ℓ` are closed
   under quantification over their own predicates on `ℕ`
   (`SecondOrderClosure ℓ`) [C]. This closure interprets classical second-order
   arithmetic `Z₂` through ¬¬-stable propositions and subsets (Swan's argument,
   recorded by de Jong and Escardó 2026, Section 2.3, for `Ω¬¬`-resizing) [L, E
   for the `StableResizing` form]. Rathjen 2017, Cor. 6.7, places MLTT + UA with
   ω universes and W-types at the strength of KP plus n recursively inaccessible
   ordinals for every n, far below `Z₂` [L]; with hypothesis (H) of
   [resizing-free-zf.md](resizing-free-zf.md) for the HITs of Cubical Agda, no
   `--safe` proof of either atom exists, and no interpretation of `T + atom` into
   `T` that sends `⊥` to an uninhabited type exists either, since interpretations
   compose [E, under (H) and Con(Z₂)].
3. **What a sealing of classical logic is, and why it works.** The ¬¬-sealing is
   the Gödel–Gentzen negative translation: it does not change proof-theoretic
   strength. A sealing of impredicativity would be an interpretation that raises
   strength above everything a predicative type theory reaches, so it cannot be
   a construction of that theory. Categorically: internal sheaves over a
   predicative category with small maps form again a predicative category with
   small maps (van den Berg and Moerdijk, Aspects III) [L]; sheafification never
   produces a subobject classifier that was not there.

## What the probe proves

`SealedUniverse.agda`, with the names of `src`:

| Statement | Meaning | Mark |
| --- | --- | --- |
| `StableResizing→SecondOrderClosure` | for every `F : (ℕ → Ω♯ ℓ) → Ω♯ ℓ` there is `Q : Ω♯ ℓ` with `⟨ Q ⟩♯ ≃ ((X : ℕ → Ω♯ ℓ) → ⟨ F X ⟩♯)`; the quantified proposition is stable at level `ℓ+1`, resizes, and the copy is stable | [C] |
| `Ω♯Resizing→SecondOrderClosure` | the same, quantifying over the small copy of the predicates | [C] |
| `PropUniverse` | a sealed universe: `U : hProp ℓ → hProp ℓ`, `⊥∈U`, `Π∈U` over families indexed by any `A : Type ℓ` | definition |
| `¬∈U`, `stable∈U` | every negation, hence every stable proposition, lies in every sealed universe | [C] |
| `Ω♯≃stableCarrier` | `Ω♯ ℓ` is the type of stable members of `U` | [C] |
| `small→Ω♯Resizing` | a small sealed universe gives `Ω♯Resizing ℓ` | [C] |
| `stableUniverse`, `Ω♯Resizing→smallStableUniverse` | the stable propositions form a sealed universe, small under `Ω♯r` | [C] |
| `Ω♯Resizing↔sealed` | `Ω♯Resizing ℓ` is the smallness of some sealed universe | [C] |

The closure under `Π` over small families is what separates a sealed universe
from the Booleans: `Bool` is a small type of propositions containing `⊥`, but
`A → Q` for an arbitrary small `A` and decidable `Q` is not decidable. The
Booleans seal the decidable fragment of logic, which is why `LEM` and `WLEM`
make `hProp` and `Ω♯` small and are themselves impredicative one level up
(`LEM→ΩResizing`, `WLEM→Ω♯Resizing` in `src`).

## Consequences for the ledger

Composing with the implications in `src` (`PropResizing→NullResizing`,
`NullResizing→StableResizing`, `Description→StableResizing`,
`ΩResizing→Ω♯Resizing`, `WLEM→Ω♯Resizing`, `LEM→PropResizing`), every cell of
the resizing grid outside the first column, and the first column one level up,
gives `SecondOrderClosure ℓ`:

| Principle | Route to `SecondOrderClosure ℓ` |
| --- | --- |
| `StableResizing ℓ` | directly |
| `NullResizing ℓ`, `PropResizing ℓ`, `Description ℓ` | through `StableResizing ℓ` |
| `Ω♯Resizing ℓ`, `ΩResizing ℓ` | directly, through `Ω♯Resizing ℓ` |
| `WLEM (ℓ-suc ℓ)`, `LEM (ℓ-suc ℓ)` | through `Ω♯Resizing ℓ` |
| any small sealed universe at level `ℓ` | through `Ω♯Resizing ℓ` |

So the status of the unprovability of `NullResizing` and `StableResizing` changes
from the conjecture recorded in [resizing-free-zf.md](resizing-free-zf.md)
("for `nr` alone the strength argument does not apply") to the same conditional
theorem as for ZF: under (H) and Con(`Z₂`), neither atom, nor the description
principle, is provable in `T`. The argument needs no set theory, no union and no
power set; `ℕ` and the function types suffice. The independence questions F5,
F7, F8 and F9 of [../open-questions.md](../open-questions.md) are not affected:
they concern implications between the atoms, not their provability.

`SecondOrderClosure ℓ` is a candidate fourth question for the grid, "is the
universe closed under quantification over its own predicates", and it is the
common content of the two atoms of the book. Whether it is strictly weaker than
both (`SecondOrderClosure ℓ ⇏ Ω♯Resizing ℓ` and `⇏ StableResizing ℓ`) is open
[E]; it is not a smallness statement about any type, so neither model F nor
model K of [../models/](../models/) decides it as they stand.

## Why no sealing escapes

Any sealing is an interpretation `I` of `T + P` into `T`, where `P` is the
principle sealed. Three families cover the known constructions:

| Sealing | Example | Why impredicativity does not pass |
| --- | --- | --- |
| modal, sheaf, forcing | `¬¬`-sheaves (this book), Kripke and sheaf models, the forcing branch | the modal propositions form a sealed universe; their smallness is `Ω♯r` [C]; Grothendieck toposes and ∞-toposes over a classical metatheory all have a small `Ω`, so no sheaf model over such a metatheory refutes resizing either (Shulman 2019) [L]: the countermodels are realizability (Uemura 2018, impredicative universe without resizing) and Swan's presheaf models under Brouwerian principles [L] |
| realizability, PER, assemblies | modest sets, `PER`s on `ℕ` | the impredicative `∀` is an intersection over all PERs, which needs the metatheory's power set or an impredicative `Prop`; built in a predicative metatheory the result is a ΠW-pretopos with no subobject classifier (van den Berg and Moerdijk, Aspects II) [L] |
| syntactic, term models | a small type of formulas of higher-order logic with a truth predicate | truth of `∀X. φ(X)` must range over all predicates, not only the formulas; the substitutional reading is the normalization problem of System F, whose proof needs full second-order comprehension (Girard) [L]; a definable sound truth predicate for such a universe is a model of `Z₂` and is excluded by (H) |

The common denominator is the one line of the strength argument: a sealed
universe closed under `∀` over its own predicates on `ℕ`, with `⊥` kept
uninhabited, is a model of `Z₂` inside `T`.

## What remains available without the atoms

- **One level up.** `hProp ℓ : Type (ℓ-suc ℓ)` is closed under `Π` over
  `Type ℓ`; impredicativity relative to a fixed universe is the ordinary
  hierarchy. Universe polymorphism gives this schematically, never as one object
  (the `Setω` and level loopholes in [resizing-free-zf.md](resizing-free-zf.md)).
- **Dissolving particular uses.** Set quotients, images and truncations are
  HITs, so the uses of a small `Ω` for quotients and images need no resizing;
  the HoTT book's `V` satisfies CZF with no atom (Thm. 10.5.8) [L]; predicative
  order theory replaces small complete lattices by large ones with small bases
  (de Jong and Escardó 2021, 2023) [L]. These are case-by-case replacements, not
  a sealed universe, and de Jong and Escardó's Theorem 35 shows the limit: a
  nontrivial small `δ`-complete poset is `Ω¬¬`-resizing, a positive one is
  `Ω`-resizing [L]. Their theorem is the order-theoretic twin of
  `Ω♯Resizing↔sealed` (suprema over propositions there, `Π` over small types
  here).
- **Arithmetic conservativity.** Type theory with one universe level proves the
  same first-order arithmetical statements as higher-order Heyting arithmetic
  (van den Berg and Otten 2023) [L]: for arithmetic conclusions, the strength
  the atoms add is not what is missing; what is missing is the object `Ω`.

## References [L]

- de Jong, T., Escardó, M. H. (2021). Predicative aspects of order theory in univalent foundations. FSCD 2021; LMCS 19(2), 2023. Theorem 35.
- de Jong, T., Escardó, M. H. (2023). On small types in univalent foundations. LMCS 19(2). Definition 2.4, Propositions 2.5 and 2.7.
- de Jong, T., Escardó, M. H. (2026). Examples and counterexamples of injective types. arXiv:2601.12536. Section 2.3: `Ω¬¬`-resizing is unprovable (Swan).
- Girard, J.-Y. (1972). Interprétation fonctionnelle et élimination des coupures de l'arithmétique d'ordre supérieur. Thèse d'État.
- Rathjen, M. (2005). The constructive Hilbert program and the limits of Martin-Löf type theory. Synthese 147.
- Rathjen, M. (2017). Proof theory of constructive systems: inductive types and univalence. In Feferman on Foundations, Springer. Theorem 6.5, Corollary 6.7. arXiv:1610.02191.
- Rijke, E., Shulman, M., Spitters, B. (2020). Modalities in homotopy type theory. LMCS 16(1). Modal types are closed under Π.
- Shulman, M. (2019). All (∞,1)-toposes have strict univalent universes. arXiv:1904.07004.
- Swan, A. W. Unpublished work on the failure of propositional resizing in presheaf models under Brouwerian principles, and the Z₂ argument, both as cited by de Jong and Escardó 2026.
- Uemura, T. (2018). Cubical assemblies, a univalent and impredicative universe and a failure of propositional resizing. TYPES 2018, LIPIcs 130. arXiv:1803.06649.
- van den Berg, B., Moerdijk, I. (2011, 2012). Aspects of predicative algebraic set theory II: realizability; III: sheaves. TCS 412; APAL 163. arXiv:0801.2305, 0912.1242.
- van den Berg, B., Otten, D. (2023). Conservativity of type theory over higher-order arithmetic. arXiv:2308.15288.
- Univalent Foundations Program (2013). Homotopy Type Theory. Sections 3.5 and 10.5.
