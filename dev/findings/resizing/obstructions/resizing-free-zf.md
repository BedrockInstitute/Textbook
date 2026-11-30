# No ZF without resizing: the obstruction and its exact location

Status: 2026-10-12. Probes: [Fail-NullStable.agda](../probes/Fail-NullStable.agda),
[Fail-IEM.agda](../probes/Fail-IEM.agda), [Fail-GlueBig.agda](../probes/Fail-GlueBig.agda),
[Fail-ForallSmall.agda](../probes/Fail-ForallSmall.agda),
[Regress.agda](../probes/Regress.agda),
[PowerUniverseError.agda](../probes/PowerUniverseError.agda),
[SetOmegaData.agda](../probes/SetOmegaData.agda),
[SetOmegaPath.agda](../probes/SetOmegaPath.agda),
[InternalResizing.agda](../probes/InternalResizing.agda),
[SharpPlusResizing.agda](../probes/SharpPlusResizing.agda). The expected-failure
probes pass when the compiler rejects them with the quoted message. First
written 2026-10-08 (the predicative and internal-resizing studies of the
resizing investigation), ported 2026-10-12.

## Verdict

With no resizing, no excluded middle and no choice there is no `--safe`
Cubical Agda proof that any structure, whether an extension of `V♯`, a
`Setω`-sized hierarchy or a level-polymorphic family, satisfies ZF, Z, Mac Lane
set theory, or even the intuitionistic theory S₀ = extensionality, pairing,
union, infinity, power set and `Δ₀`-separation in the book's sheaf-valued
semantics, provided the metatheory has the consistency strength proof
theorists expect of it (hypothesis (H) below) [E, conditional]. Forcing cannot
help, because every construction inside the type theory is a construction of
the type theory, and forcing is conservative in consistency strength over its
ground [E, L].

The same hypothesis excludes each atom on its own, with no set theory in the
argument: `StableResizing ℓ` and `Ω♯Resizing ℓ` each make `Ω♯ ℓ` closed under
quantification over its own predicates on `ℕ`, which interprets `Z₂` through
stable propositions and subsets, and a small universe of propositions that
contains `⊥` and is closed under `Π` over small families is exactly `Ω♯r`
[C, SealedUniverse; E for the step to `Z₂`]. So under (H) neither `sr`, `nr`,
`PropResizing`, `Description` nor `Ω♯r` is provable, and no construction of `T`
that keeps `⊥` uninhabited (a modality, a sheaf or realizability model, a
syntactic universe) can seal one of them; see
[sealed-universes.md](sealed-universes.md).

Unconditionally, the sheaf hierarchy is locally small and its weak model holds
with no assumption, and the assumption is spent at exactly two places:
presentations (Ω♯-resizing, the presentation theorem) and excluded middle one
level up (null resizing) [C, in src: `V.Model.presentation`, `V.Model.liftV`,
`LEM♯⁺↔NullResizing` in [ExcludedMiddleOneLevelUp.agda](../probes/ExcludedMiddleOneLevelUp.agda)].

## The conditional impossibility

Let T be Cubical Agda 2.8 with `--safe --cubical --guardedness`, universe
polymorphism, `Setω`, inductive and higher inductive types, induction-recursion,
inductive-inductive definitions and coinductive records, with no further
axioms.

- **Lemma A (soundness) [E].** The sheaf truth values with the connectives of
  `Connectives` form a Heyting algebra closed under the quantifiers of
  `FOL.Semantics` (this is what `FOL.ZFStructure.hyperdoctrine` records). So
  intuitionistic first-order logic is sound for the semantics: a derivation of
  ⊥ in a theory whose axioms T proves in a structure gives, primitive
  recursively, a closed T-term of the empty type. PRA ⊢ Con(T) → Con(S).
- **Lemma B (what the axioms contain) [L].** S₀ interprets higher-order Heyting
  arithmetic, which interprets classical higher-order arithmetic by the
  negative translation (Troelstra and van Dalen, Constructivism in Mathematics
  II, ch. 11; Lambek and Scott, Part II), which contains Z₂. So
  PRA ⊢ Con(S₀) → Con(Z₂). With Boolean truth values S₀ is bounded Zermelo
  set theory and the step is immediate (Mathias 2001).
- **Hypothesis (H).** Z₂ (or a fixed subsystem whose ordinal is above those of
  the analysed type theories) proves Con(T).
- **Theorem [E, under (H) and Con(Z₂)].** No `--safe` proof in T of
  `isZFModel 𝒮` for any `𝒮`, nor of any structure satisfying S₀ in any
  Heyting-valued semantics definable in T. Otherwise Z₂ ⊢ Con(Z₂).

Without (H) the statement is still informative: a predicative proof of S₀ in T
would show that Cubical Agda without resizing is at least as strong as
second-order arithmetic.

Status of (H) [L]: proved for every analysed fragment (Martin-Löf type theory
with one universe and no W: Γ₀, Feferman 1982; ML₁W: ψ_{Ω₁}(Ω_{I+ω}), Setzer
1998; W-types with ω universes, superuniverses, the Mahlo universe,
induction-recursion: Rathjen 1994, Rathjen, Griffor and Palmgren 1998, Setzer
2000, Dybjer and Setzer 2003; all well below Π¹₂-comprehension, Rathjen 2005).
No ordinal analysis exists for cubical type theory with HITs; the known models
(Coquand, Huber and Mörtberg 2018; Lumsdaine and Shulman 2020) live in ZFC
with inaccessibles or in CZF with universes and give only
Con(ZFC + ω inaccessibles) → Con(T). The nLab records that the cubical model
can be carried out in CZF + REA with a sequence of universes. (H) is the
working assumption of the field for T itself, not a theorem for the exact
feature set of Cubical Agda 2.8. See [open-questions.md](../open-questions.md),
F14.

## Loopholes, closed

| Route | Verdict | Reason |
| --- | --- | --- |
| Kripke or forcing models indexed by universe levels; collapsing `ℓ+1` onto `ℓ` | no [E] | `Level` has no eliminator, no limit level, and `(ℓ : Level) → Type ℓ` lives in `Setω`; a level-indexed family is a scheme, not an object; a collapse of `Ω♯⁺ ℓ` or `Ω♯ ℓ` is the assumption being avoided |
| level-shifting power sets and a cumulative `V♯` over all levels | no [E] | the power set of an `ℓ`-set can be defined one level up, but "every subset of an `ℓ`-set equals an `ℓ`-indexed set" is literally resizing of stable propositions, since every stable proposition is `∅ ∈ z` for a suitable `z` (`sub`); the tower models a level-stratified theory, not ZF in one carrier |
| large carriers: `Setω` and level-polymorphic families | no [C for the two probes] | `data Vω : Setω` with `sett : {ℓ} (X : Type ℓ) → (X → Vω) → Vω` is accepted (`SetOmegaData`); `x ≡ y` for `x y : Vω` is rejected with `Typeω != Type _ℓ` (`SetOmegaPath`), so membership, truncation and a `ZFStructure` cannot be formed; `Setω` adds no strength |
| the naive power set `𝒫 (sett X ix) = sett (X → hProp ℓ) …` | no [C] | rejected with `Type (ℓ-suc ℓ) != Type ℓ` (`PowerUniverseError`); the book's `𝒫V` indexes by `⟪ v ⟫ → Ω` with `Ω` from `Ω♯r` |
| the forcing branch | no help [E] | it transfers axioms from a ground that has ZFC (power set of the extension from the ground's power set of names, Boolean values only for definable predicates through ground separation); nothing in it creates a power set or a presentation |

## Where the level gap sits, and why it cannot move

Definitions in `Base.DoubleNegationSheaf`: `isNull ℓ₀ Q` tests `Q` against
irrefutable propositions at level `ℓ₀` only; `Ω♯ ℓ` is the same-level case,
`Ω♯⁺ ℓ` sits one level up; `irrefutable♯` glues only along `hProp ℓ₀`.

- At a single level everything is free [C, in src `Base.InternalClassical`]: a null
  `ℓ`-proposition is stable, an irrefutable truncation is a sheaf existential,
  every `ℓ`-proposition is decided in the sheaf existential, and the sheaf
  existential of an `ℓ`-type is its double negation.
- The one-level proofs fail exactly at the level when the proposition is at
  `ℓ+1` [C, expected failures]: `null→stable` (`Fail-NullStable`,
  `[UnequalLevel] (ℓ-suc (ℓ-suc ℓ)) != ℓ-zero`), excluded middle (`Fail-IEM`,
  `decProp P` is not an `hProp ℓ`).
- The shift is forced by the HIT [C, expected failures]: a hierarchy at
  `Type (ℓ+1)` cannot glue along `hProp (ℓ+1)` (`Fail-GlueBig`,
  `[ConstructorDoesNotFitInData]`), so the topology of `V♯` is one level below
  its carrier; and the unbounded universal quantifier over `V♯` cannot be
  valued in `Ω♯ ℓ` (`Fail-ForallSmall`), so the truth values of unbounded
  formulas are at `ℓ+1`. Raising everything by one level reproduces the gap one
  level up: a gluing constructor along irrefutable propositions of level `ℓ+1`
  cannot be added to a HIT of level `ℓ+1` (`Regress`, the same constructor
  error). This regress is why the stable reading needs the description
  principle or the completion `V⁺` rather than a bigger HIT; see
  [stable-reading.md](../principles/stable-reading.md).
- Internal resizing is not weaker than null resizing [C, InternalResizing]:
  the internal statement "every `P : Ω♯⁺ ℓ` is, in the sheaf existential,
  equivalent to some `Q : Ω♯ ℓ`" (`NullResizing♯`) is a null proposition, it
  follows from `LEM♯⁺`, and it extracts to `NullResizing` because `Ω♯ ℓ` is a
  sheaf and the small copy is unique. Nothing is found for free inside the
  sheaf logic.
- The composite Ω♯⁺-resizing, "`Ω♯⁺ ℓ` is small", is exactly `nr ∧ Ω♯r`
  [C, SharpPlusResizing]; the book states the join in prose only. The two
  halves are spent at different places: `Ω♯r` on presentations, union, power
  set, numerals and the codes, `nr` only on separation for formulas with
  unbounded quantifiers and on excluded middle at `ℓ+1`. That `Ω♯⁺-resizing`
  is strictly weaker than the two-level `ΩResizing (ℓ-suc ℓ) ℓ` of the earlier
  book is a conjecture [E]: it should fail in a model where the ¬¬-subtopos has
  a small classifier but the ambient universe does not. For `nr` alone the
  set-theoretic form of the strength argument does not apply (no union, no
  power set), but the arithmetic form does: `nr → sr`, and `sr` already closes
  `Ω♯ ℓ` under second-order quantification over `ℕ`
  [C, SealedUniverse `StableResizing→SecondOrderClosure`], which interprets
  `Z₂` (Swan's argument, de Jong and Escardó 2026, Section 2.3 [L]). Under (H)
  the unprovability of `nr` and of `sr` is therefore the same conditional
  theorem as for ZF, not a conjecture; recorded 2026-10-13 in
  [sealed-universes.md](sealed-universes.md). (De Jong and Escardó 2023 mention
  this "weaker variation" for ¬¬-stable propositions after their Prop. 2.5
  without treating it [L].)

## What is provable without resizing [L, C, E]

| Target | Plain HoTT `V` | Sheaf `V♯`, sheaf reading | Aczel W-type setoid, ¬¬-logic |
| --- | --- | --- | --- |
| extensionality, ∈-induction | yes | yes [C, src] | yes |
| ∅, pairing, infinity | yes | yes [C, src] | yes |
| union | yes (monic presentation) | blocked: Union ⟺ joint presentations, see [presentations-and-union.md](../principles/presentations-and-union.md) | yes (index types are literal) |
| `Δ₀`-separation | yes | yes [C, src] | yes |
| full separation | no | no | no |
| replacement | yes (functional) | yes, data form [C, src] | fails: no extraction from `¬¬∃` |
| collection | open (HoTT book, below Cor. 10.5.9) | open, conjecture no | fails (double-negation shift) |
| exponentiation, subset collection | yes | open, conjecture no | no |
| power set | no | no | no |
| internal excluded middle | no | `Δ₀` formulas only | all formulas |
| theory reached | CZF (HoTT book Thm. 10.5.8) | below KP (no union) | classical bounded Zermelo minus power set and collection |

Named targets: ZF⁻ with collection has the strength of Z₂ and full separation
needs small truth values of unbounded formulas, not reachable; CZF is reachable
in the plain `V` without resizing, intuitionistic and not an extension of
`V♯`; CZF + Pow has the strength of KP(𝒫) (Rathjen 2012) and is excluded;
classical KP has no strength obstruction, but neither predicative route
reaches it (the sheaf route lacks union, the ¬¬ route lacks `Δ₀`-collection);
Z with bounded separation contains S₀ and is excluded; reading sets as
level-`ℓ` classes does not help, since the class of all subclasses is not a
class at the same level.

## References [L]

- Aczel, P. (1978). The type theoretic interpretation of constructive set theory. Logic Colloquium '77.
- Bell, J. L. (2005). Set Theory: Boolean-Valued Models and Independence Proofs, 3rd ed. OUP.
- Coquand, T., Huber, S., Mörtberg, A. (2018). On higher inductive types in cubical type theory. LICS 2018.
- de Jong, T., Escardó, M. H. (2023). On small types in univalent foundations. LMCS 19(2). arXiv:2111.00482.
- Dybjer, P., Setzer, A. (2003). Induction-recursion and initial algebras. APAL 124.
- Feferman, S. (1982). Iterated inductive fixed-point theories: application to Hancock's conjecture.
- Friedman, H. (1973). The consistency of classical set theory relative to a set theory with intuitionistic logic. JSL 38.
- Gylterud, H. R. (2018). From multisets to sets in homotopy type theory. JSL 83(3).
- Jech, T. (2003). Set Theory, 3rd millennium ed. Springer.
- Lambek, J., Scott, P. J. (1986). Introduction to Higher Order Categorical Logic. CUP.
- Lumsdaine, P. L., Shulman, M. (2020). Semantics of higher inductive types. Math. Proc. Camb. Phil. Soc. 169.
- Mathias, A. R. D. (2001). The strength of Mac Lane set theory. APAL 110.
- Rathjen, M. (1994). The strength of some Martin-Löf type theories. Arch. Math. Logic 33.
- Rathjen, M., Griffor, E., Palmgren, E. (1998). Inaccessibility in constructive set theory and type theory. APAL 94.
- Rathjen, M. (2005). The constructive Hilbert program and the limits of Martin-Löf type theory. Synthese 147.
- Rathjen, M. (2012). Constructive Zermelo-Fraenkel set theory, power set, and the calculus of constructions.
- Rijke, E., Shulman, M., Spitters, B. (2020). Modalities in homotopy type theory. LMCS 16(1), Def. 2.21, Ex. 2.28 (¬¬-nullification is accessible only under resizing).
- Setzer, A. (1998). Well-ordering proofs for Martin-Löf type theory. APAL 92.
- Setzer, A. (2000). Extending Martin-Löf type theory by one Mahlo-universe. Arch. Math. Logic 39.
- Troelstra, A. S., van Dalen, D. (1988). Constructivism in Mathematics, vol. II. North-Holland.
- Univalent Foundations Program (2013). Homotopy Type Theory, sections 3.5 and 10.5.
- nLab, Proof theoretic strength of univalent type theory plus HITs.
