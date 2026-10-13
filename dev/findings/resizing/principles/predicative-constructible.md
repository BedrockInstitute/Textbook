# A predicative constructible hierarchy on the name hierarchy

Status: 2026-10-12. Probe: [TreeL.agda](../probes/TreeL.agda) (first checked
2026-10-08 as `tiered-design/TreeL`, ported to the current names 2026-10-12).
Background: [presentations-and-union.md](presentations-and-union.md).

## Why the book's `L` cannot be made resizing-free

The book's `Lset : S → S` uses the presentation `⟪_⟫` at two places: the index
type of the definable power set (`Formula ⟪ A ⟫ 1`) and the union over the
members of the stage ordinal. Both are functions out of the members of a set,
which is Ω♯-resizing (`V.Model.presentation`, in src). Mere presentations
suffice only for null goals, and "a set with an index type" is not a
proposition. So a resizing-free `L` must carry its index types in its own
construction [E, by the presentation theorem].

## What `TreeL` builds, with no assumption [C]

- `V₀`, the plain tree hierarchy, a W-type `sup : (X : Type ℓ) → (X → V₀) → V₀`,
  with `idx`, `br` and the image map `⌊_⌋ : V₀ → V♯`;
- small-truth-value satisfaction `_⊨₀_` over the index type of a tree, for the
  book's syntax `Formula (idx t) n`, with atomic relations `∈₀` (from
  `∈-small`) and `_~_` (the bisimulation of `V.Hierarchy`), connectives
  `∧₀`, `∨₀ = ¬¬(⊎)`, `⇒₀`, `∀₀`, `∃₀ = ¬¬Σ`;
- the definable subsets `defSet₀` and the definable power set `𝒟₀ : V₀ → V₀`
  (index `Formula (idx t) 1`), and the union `⋃₀` of a small family of trees;
- stages `L₀ : I → V₀` along any `ℓ`-small well-founded relation `(I, <)`,
  by `WFI.induction`, with the computation law `L₀-compute`;
- the class `isL₀ x = ∥ Σ (N : Notation) (i : I N). x ∈ᵗ ⌊ L₀ i ⌋ ∥♯`, a null
  class at level `ℓ+1` like the book's `isL`;
- `Abs.abs`: for a tree whose branches are transitive (members of a branch are
  merely indexed), every `Δ₀` formula has the same truth value under `_⊨₀_`
  and under the book's sheaf semantics on `V♯` (constants mapped by `el`,
  environments by `map el`), as an equivalence of propositions. This is the
  lemma behind `Δ₀`-separation for `L₀`, in the role of
  `FOL.Absoluteness.abs₀`.

Stages are indexed by well-founded relations, not by `V₀`-ordinals: "every
`V♯`-ordinal is merely tree-presented" is not needed with notations and is
expected to fail without a choice principle, since it would need `∥_∥♯` to
commute with `Π` over `⟪ α ⟫` [E].

Performance record [C, by the bisect of 2026-10-08]: in `Abs.abs` the
existential witness must be destructured by a pattern lambda
(`wit (m , p , q)`); the same term written with the projections `w .fst`,
`w .snd .fst` inside `∈-small` did not finish in 300 s at the 8 GB cap, and the
pattern form checks in about 1 s. Destructure Σ-witnesses by pattern before
feeding them to an `elimProp`-defined code such as `∈-small`.

## The claims around it

| Claim | Status | Evidence |
| --- | --- | --- |
| `𝒮̃ᵥ ↾ isL₀ ⊨ T₀ + Union + Δ₀-Replacement`, a KP-like fragment with infinity, full ∈-induction, intuitionistic logic and `Δ₀` excluded middle | argued, not checked [E] | the stage bookkeeping of `L.Axioms.Basic` (directedness of stages via sums of notations, monotonicity, every element of a stage is definable at the next stage) transported to notations; Union holds because every element of a stage is a `defSet₀` and comes with an index type, and the union of an indexed family is `⋃₀` |
| Power set, full separation and choice stay at the full assumption | [E] | power set bounds the stages of all constructible subsets, which needs `𝒫V` (`Ω♯r`) and a small code of `isL` (`nr`); separation needs reflection (`nr`); choice needs the well-ordering development |
| lifting theorem: under `Ω♯r`, for a `V♯`-ordinal `α` with the notation `I = ⟪ α ⟫`, `⌊ L₀ m ⌋ ≡ Lset (⟪α⟫↪ m)` by well-founded induction, using `⌊ 𝒟₀ t ⌋ ≡ 𝒟 ⌊ t ⌋` for transitive trees (`abs` plus extensionality); hence `isL₀ ≡ isL` and `𝒮̃ᵥ ↾ isL₀ ≡ 𝒮̃ʟ` | argued, not checked [E] | this would transport the resizing-free result onto the book's structure |
| `Δ₀`-Collection holds in T₀ by the mere-presentation argument; Strong Collection does not | conjecture [E] | not probed; see [open-questions.md](../open-questions.md), F11 |

## The names route [E, L]

The literature survey of 2026-10-08 (external sources only; see the
references) found no published ¬¬-sheaf or Heyting-valued model of set theory
whose carrier is a sheafified HIT with identity-type equality. Gambino's
`V^(S)` over the double-negation formal topology (APAL 137, 2006), Aczel and
Gambino's logic-enriched interpretation (JSL 71, 2006) and van den Berg and
Moerdijk's sheaf models (arXiv:0912.1242) all use names or initial algebras
with Heyting-valued or setoid equality. `TreeL.V₀` with `_⊨₀_` is that carrier
internalised, and `⋃₀` is Gambino's union. A resizing-free main theorem is
therefore best stated on `V₀` with the bisimulation as equality, then lifted
along `⌊_⌋`; the template is Gambino's Thm. 3.15(i) and Lemma 4.1:
extensionality (as bisimulation), empty set, pairing, union, infinity,
`Δ₀`-separation, ∈-induction, restricted excluded middle, plus replacement by
extraction; not Exponentiation, not Strong Collection. The costs: the book's
`ZFStructure` has identity-valued equality, so either it is generalized to an
`Ω`-valued equality or the result is stated for `V₀` with `_~_` and
transported; quotienting `V₀` by bisimulation reproduces the presentation loss,
so the quotient must be formed after resizing.

Why not "plain `V ⊨ CZF`, then sheafify": plain `V` is not a substructure of
`V♯`, its logic has no restricted excluded middle, no theorem in the literature
transfers axioms from a model `V` to its ¬¬-model (transfers go from the
metatheory), and plain `V` has no known Strong Collection either.

Classical KPω reduces to predicative type theory only through an
interpretation, not a model: Avigad, Interpreting classical theories in
constructive ones, JSL 65 (2000), Thm. 5.15 (KPω interpretable in IKPω^int,
contained in CZF, which embeds in Martin-Löf type theory) [L]. A
machine-checked `L₀ ⊨` KP-like theory with restricted excluded middle in `V₀`
would be new; see [open-questions.md](../open-questions.md), F12.

## References [L]

- Avigad, J. (2000). Interpreting classical theories in constructive ones. JSL 65(4), 1785 to 1812.
- Barwise, J. (1975). Admissible Sets and Structures. Springer.
- Gambino, N. (2006). Heyting-valued interpretations for constructive set theory. APAL 137, 164 to 188.
- Aczel, P., Gambino, N. (2006). The generalised type-theoretic interpretation of constructive set theory. JSL 71(1), 67 to 103.
- van den Berg, B., Moerdijk, I. Aspects of predicative algebraic set theory III: Sheaves. arXiv:0912.1242.
- Jäger, G. (1986). Theories for Admissible Sets. Bibliopolis.
- Mathias, A. R. D. (2001). The strength of Mac Lane set theory. APAL 110.
- Rathjen, M. (2005). The constructive Hilbert program and the limits of Martin-Löf type theory. Synthese 147.
- Rathjen, M. (2012). Constructive Zermelo-Fraenkel set theory, power set, and the calculus of constructions.
- Univalent Foundations Program (2013). Homotopy Type Theory, section 10.5.
