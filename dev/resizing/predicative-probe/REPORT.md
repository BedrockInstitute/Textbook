# Can an extension of V♯ satisfy ZF with no resizing at all?

Research probe, 2026-10-08, branch `research/resizing`. Read-only outside this
directory. Every Agda claim below was typechecked with the pinned compiler
(`--cubical --safe --guardedness`, no postulates, no holes); see section 5.
Claims marked **cited** rest on the literature, claims marked **conjecture** are
my own assessment and are not established here.

## 1. Verdict

**No.** With no resizing (no `ΩResizing`, no `Resizing`, no LEM, no choice)
there is no `--safe` Cubical Agda proof that any structure, whether an
extension of `V♯`, a Setω-sized hierarchy or a level-polymorphic family,
satisfies ZF, Z, Mac Lane set theory, or even the intuitionistic theory
"Ext + Pair + Union + Infinity + Power Set + Δ₀-Separation" in the book's
Ω♯-valued semantics, *provided* the metatheory of Cubical Agda has the
consistency strength proof theorists expect of it (hypothesis **(H)** in
section 2). Forcing-like methods cannot help, because any construction carried
out inside the type theory is a construction of the type theory, and forcing
is conservative in consistency strength over its ground. The power set axiom
is the barrier: an intuitionistic power set of ω already yields higher-order
arithmetic.

A sharper, unconditional, machine-checked result explains where the book's
assumption is really spent. Without resizing, the sheaf hierarchy `V♯` is still
**locally small** and its membership is still a small ¬¬-stable proposition
(probe `LocallySmall`), and Δ₀-separation (probe `Separation0`) and
sheaf-existential extraction for Replacement (probe `Extract`) are free. But the
**presentations** `⟪ v ⟫` are not: the members of the two-element set
`{∅, {∅}}` form a type equivalent to the type of ¬¬-stable ℓ-propositions
(probe `PresentationNeedsResizing`), so the lemma `V.Presentation.small` already
implies Ω¬¬-resizing (`Corollary`). Everything in `V.Constructions` that goes
through `⟪_⟫` (union, successor, numerals, separation, power set) is therefore
blocked predicatively at the presentation step, not only at the power set.

The only targets available without resizing are: (a) the intuitionistic theory
CZF in the plain (non-sheaf) hierarchy, a known result (HoTT book, Theorem
10.5.8) that is not an extension of `V♯` and not classical; (b) in `V♯` with the
Ω♯-logic, a fragment with Extensionality, Foundation, ∅, Pair, Infinity,
Δ₀-Separation and Replacement but without Union; (c) in an Aczel W-type setoid
model with ¬¬-valued logic, classical "bounded Zermelo minus Power Set" without
Replacement or Collection. Section 4.4 details these; section 6 gives
recommendations.

## 2. The obstruction

### 2.1 Setting

Let **T** be the metatheory actually used: Cubical Agda 2.8.0 with `--safe`,
`--cubical`, `--guardedness`, universe polymorphism over `Level`, `Setω`,
inductive and higher inductive types, induction-recursion and
inductive-inductive definitions, coinductive records, with no further axioms.
`FOL.ZFModel.isZFModel` is a record of closure conditions on a
`ZFStructure (ℓ-suc ℓ) (Ω♯ ℓ)`: extensionality, well-foundedness (`WellFounded♯`),
and `isContr (SetOf Q)` for the predicates of empty set, pair, union, separation
over all object-language formulas, replacement, power set and infinity.
Truth values are `Ω♯ ℓ`, the (ℓ+1)-propositions null for dense ℓ-propositions;
`sheafTruth` makes them a `TruthValues` with ∧, ∨̃, ⇒, ∀̃, ∃̃. The book has no
deduction calculus, and without `Ωr` the record does not state excluded middle
(`Classical.excluded-middle` needs `Resizing`).

### 2.2 What a proof would give

**Lemma A (soundness, metatheoretic).** `Ω♯ ℓ` with the connectives of
`Connectives` is a Heyting algebra closed under the quantifiers used by
`FOL.Semantics` (this is what `FOL.ZFStructure.hyperdoctrine` records as a
`Hyperdoctrine`). Hence intuitionistic first-order logic is sound for the
semantics: for every derivation π of a sequent Γ ⊢ φ there is a T-term
turning proofs of the premises into a proof of `⟨ ⊨ φ ⟩♯`. The interpretation
of ⊥ is `⊥̃ = (⊥ , null⊥ ℓ)`, whose carrier is the empty type. So if a theory
**S** is derivable from axioms that T proves hold in a structure, then from a
derivation of ⊥ in S one obtains, primitive recursively in π, a closed T-term of
the empty type. This is an interpretation argument of the usual kind and is
formalizable in PRA: PRA ⊢ Con(T) → Con(S). It does not need the code to contain
a deduction calculus or classical logic; the only properties used are the
Heyting-algebra laws and the quantifier laws, which `hyperdoctrine` proves.

**Lemma B (what the axioms contain).** Let S₀ be the intuitionistic theory
with Extensionality, Pairing, Union, Infinity (ω with the numerals of
`isZFModel`), Power Set and Δ₀-Separation. Any `isZFModel` contains S₀ (full
separation and replacement are extra). S₀ interprets higher-order Heyting
arithmetic HAH (comprehension bounded by `𝒫ⁿ(ω)` is Δ₀), and HAH interprets
classical higher-order arithmetic PA_ω by the Gödel–Gentzen negative
translation (**cited**: Troelstra–van Dalen, vol. II, ch. 11; Lambek–Scott,
Part II). PA_ω contains full second-order arithmetic Z₂. So
PRA ⊢ Con(S₀) → Con(Z₂). (If, as in the book, truth values are Boolean, S₀ is
simply bounded Zermelo set theory Z₀ and Con(S₀) → Con(Z₂) is immediate since
Z₀ ⊢ "V_{ω+1} ⊨ Z₂" with a Δ₀-definable satisfaction relation; Mathias 2001
discusses these systems.)

**Hypothesis (H).** Z₂ (or any fixed subsystem of it whose ordinal is above
those of the analysed type theories) proves Con(T). Equivalently: T is not of
the strength of second-order arithmetic.

Conditional impossibility theorem: assume (H) and Con(Z₂). Then there is
no `--safe` proof in T (with no resizing or other axioms) of
`isZFModel 𝒮` for any `𝒮`, nor of any structure satisfying S₀ in the Ω♯-valued
or any other Heyting-valued semantics definable in T.

*Proof.* Such a proof gives PRA ⊢ Con(T) → Con(S₀) → Con(Z₂) by Lemmas A, B.
With (H), Z₂ ⊢ Con(T), hence Z₂ ⊢ Con(Z₂), contradicting Gödel's second
incompleteness theorem for the consistent theory Z₂. ∎

Stated without (H), the result is still informative: a predicative proof of
S₀ in T would show Con(T) → Con(Z₂), that is, Cubical Agda without resizing
would be at least as strong as second-order arithmetic. Since the *purpose* of
the predicative design is to stay far below that, the construction would be a
major proof-theoretic result, not an engineering task.

### 2.3 Status of (H)

What is published (**cited**):

- ML type theory with one universe and no W: Γ₀ (Feferman 1982, Hancock's
  conjecture, also for ω universes).
- ML₁W (W-type, one universe): ψ_{Ω₁}(Ω_{I+ω}), "slightly more than KPI,
  (Δ¹₂-CA)+BI and Feferman's T₀" (Setzer 1998, APAL 92).
- W-types with ω universes, universe operators, superuniverses, Mahlo universe,
  induction-recursion: Rathjen 1994 (Arch. Math. Logic 33), Rathjen–Griffor–
  Palmgren 1998 (APAL 94), Setzer 2000 (Arch. Math. Logic 39, KPM for the
  Mahlo universe), Dybjer–Setzer 2003 (APAL 124), surveyed in Setzer 2004 and
  Rathjen 2005 (Synthese 147). Rathjen's assessment there is that all these
  theories lie well below Π¹₂-comprehension, hence far below Z₂.
- Cubical type theory with HITs: no ordinal analysis exists. The known models
  (Coquand–Huber–Mörtberg 2018; Lumsdaine–Shulman 2020 for general HITs) live
  in ZFC with inaccessibles or in CZF with universes and give only
  Con(ZFC + ω inaccessibles) → Con(T), which does not yield (H).
- Propositional resizing is validated by the simplicial and cubical-assembly
  models and is independent of predicative univalent foundations; de Jong–
  Escardó 2023 (LMCS 19) survey the resizing principles and show that many
  natural "smallness" statements are equivalent to them.

So (H) is proved for every fragment of T that has been analysed and is the
working assumption of the field for T itself; it is not a theorem for the exact
feature set of Cubical Agda 2.8. I state the obstruction as conditional on it.
Note that the book's own experience matches the picture: with `Ωr` it proves
`V⊨ZF`, so T + ΩResizing is at least as strong as ZF; the point of the
question is whether the ZF strength can be obtained without paying for it, and
the answer is that it cannot.

### 2.4 Why forcing does not change this

A Boolean- or Heyting-valued model V^B over a ground M proves Con(M-theory) →
Con(extension theory) and nothing more (Bell 2005, ch. 1–2; Jech 2003, ch. 14).
Inside T every forcing construction is a T-construction, so the extension is a
T-model and the theorem applies. Concretely, the forcing branch obtains the
power set of the extension from the ground's power set of names
(`research/forcing/notes/k0-powerset-*.md`, K6 Power Set transfer), and its
Boolean values exist only for definable predicates because suprema come from
Separation in the ground (`hyperdoctrine-forcing-study.md`, section 1). Forcing
presupposes power sets; it does not manufacture them.

## 3. References

- Aczel, P. (1978). The type theoretic interpretation of constructive set theory. Logic Colloquium '77.
- Bell, J. L. (2005). *Set Theory: Boolean-Valued Models and Independence Proofs*, 3rd ed. OUP.
- Coquand, T., Huber, S., Mörtberg, A. (2018). On higher inductive types in cubical type theory. LICS 2018.
- de Jong, T., Escardó, M. H. (2023). On small types in univalent foundations. LMCS 19(2). arXiv:2111.00482.
- Dybjer, P., Setzer, A. (2003). Induction-recursion and initial algebras. APAL 124.
- Feferman, S. (1982). Iterated inductive fixed-point theories: application to Hancock's conjecture. In *Patras Logic Symposion*.
- Friedman, H. (1973). The consistency of classical set theory relative to a set theory with intuitionistic logic. JSL 38, 315–319.
- Gylterud, H. R. (2018). From multisets to sets in homotopy type theory. JSL 83(3).
- Jech, T. (2003). *Set Theory*, 3rd millennium ed. Springer.
- Lambek, J., Scott, P. J. (1986). *Introduction to Higher Order Categorical Logic*. CUP.
- Lumsdaine, P. L., Shulman, M. (2020). Semantics of higher inductive types. Math. Proc. Camb. Phil. Soc. 169.
- Mathias, A. R. D. (2001). The strength of Mac Lane set theory. APAL 110.
- Rathjen, M. (1994). The strength of some Martin-Löf type theories. Arch. Math. Logic 33.
- Rathjen, M., Griffor, E., Palmgren, E. (1998). Inaccessibility in constructive set theory and type theory. APAL 94.
- Rathjen, M. (2005). The constructive Hilbert program and the limits of Martin-Löf type theory. Synthese 147, 81–120.
- Rathjen, M. (2012). Constructive Zermelo–Fraenkel set theory, power set, and the calculus of constructions. In *Epistemology versus Ontology*, Springer. (CZF + Pow ≡ KP(𝒫) ≡ MLV_P.)
- Rathjen, M. (2014). Relativized ordinal analysis: the case of Power Kripke–Platek set theory. APAL 165.
- Setzer, A. (1998). Well-ordering proofs for Martin-Löf type theory. APAL 92.
- Setzer, A. (2000). Extending Martin-Löf type theory by one Mahlo-universe. Arch. Math. Logic 39.
- Setzer, A. (2004). Proof theory of Martin-Löf type theory: an overview. Math. Sci. Hum. 165.
- Troelstra, A. S., van Dalen, D. (1988). *Constructivism in Mathematics*, vol. II. North-Holland.
- Univalent Foundations Program (2013). *Homotopy Type Theory*, §10.5 (bisimulation Lemma 10.5.5, monic presentation, Theorem 10.5.8: V is a model of CZF; separation only for U-small predicates; no power set).
- `Cubical.HITs.CumulativeHierarchy.{Base,Properties}` in cubical 0.9 (`identityPrinciple`, `MonicPresentation`, `presentation`).

## 4. Loopholes

### 4.1 Forcing or Kripke models indexed by universe levels; "collapsing" ℓ+1 onto ℓ

`Level` is an abstract type with `lzero`, `lsuc`, `_⊔_`; it has no eliminator,
so no type family can be defined by recursion on levels, no "limit" level
exists, and `(ℓ : Level) → Type ℓ` lives in `Setω`. A Kripke model indexed by
levels would be a family `M : (ℓ : Level) → ZFStructure …`, which is a scheme,
not an object; its "colimit" is a `Setω` type (see 4.3). A collapse of ℓ+1
onto ℓ is exactly `Resizing (ℓ-suc ℓ) ℓ` restricted to whatever is collapsed; the
smallest case that matters, collapsing `Ω♯ ℓ` or `Ω₀`, is the assumption we
are trying to avoid. And by section 2 no such construction can exist inside T.
**Verdict: no.**

### 4.2 Level-shifting power sets and a cumulative V♯ over all levels

Take `V♯ {ℓ} ↪ V♯ {ℓ-suc ℓ}` and let the power set of an ℓ-set live at ℓ+1.
Nothing stops the *definition* of `𝒫 (sett X ix) = sett (X → Ω₀) …` one level
up. But in the union structure, "z ⊆ y" for an (ℓ+5)-indexed z and an ℓ-indexed
y = `sett X ix` is `∀ a. ix a ∈ z`, and the subset `{a : X | ix a ∈ z}` has index
type `Σ (a : X) ⟨ ix a ∈ z ⟩`, which lives at level ℓ ⊔ (level of z). Since
every ¬¬-stable proposition at level ℓ′ is of the form `∅ ∈ z` for a suitable z
(the probe's `sub`), "every subset of an ℓ-set is equal to an ℓ-indexed set"
is literally `Resizing ℓ′ ℓ` for stable propositions. So the cumulative
hierarchy satisfies only a *level-stratified* power set, which is not the ZF
axiom in any single carrier. The strength bound applies regardless.
**Verdict: no; the tower is a cumulative-universe model of a stratified theory, not of ZF.**

### 4.3 Large carriers: Setω and level-polymorphic families

Probe `SetOmegaData` shows that `data Vω : Setω` with `sett : {ℓ} (X : Type ℓ) → (X → Vω) → Vω`
is accepted. Probe `SetOmegaPath` shows that `x ≡ y` for `x y : Vω` is rejected
(`Typeω != Type _ℓ`): path types, `fiber`, propositional truncation and hence
membership cannot be formed as types at any level, and `ZFStructure` requires
`S : Type ℓ` and `Ω : Type ℓΩ`. Even if one wrote a bespoke Setω logic, Setω
adds no strength (it is a limit sort without elimination), so section 2
applies. **Verdict: no.**

### 4.4 Weaker or modified targets

What is provable without resizing, and in which hierarchy:

| Target | Plain HoTT V (HoTT book / cubical lib) | Sheaf V♯, Ω♯-logic | Aczel W-type setoid, ¬¬-logic |
|---|---|---|---|
| Extensionality, ∈-induction | yes | yes (`V.Hierarchy`) | yes |
| ∅, Pair, Infinity | yes | yes (ω via `Fin`-indexed numerals, not `sucV`) | yes |
| Union | yes (monic presentation) | **blocked**: needs `⟪_⟫`, hence Ω¬¬-resizing (probe 2) | yes (index types are literal) |
| Δ₀-Separation | yes | yes (probes 1, 5) | yes |
| Full Separation | no (needs resizing) | no | no |
| Replacement | yes | yes for sheaf-existential uniqueness (probe `Extract`) | **fails**: no extraction from ¬¬∃ |
| Collection | yes (Strong Collection) | open; conjecture no | fails (double-negation shift) |
| Exponentiation / Subset Collection | yes | open; conjecture no | no |
| Power Set | no | no | no |
| Internal LEM | no | Δ₀ formulas only | all formulas |
| Theory reached | CZF (HoTT book Thm 10.5.8, **cited**) | below KP (no Union) | classical bounded Zermelo minus Power Set and Collection |

Comments per target:

- **ZF⁻ (no Power Set, full Separation, Collection).** Classical ZF⁻ with
  Collection has the strength of Z₂ (H(ω₁) models it), and full Separation
  needs the truth values of unbounded formulas to be small. Not reachable.
- **CZF.** Reachable in the plain V without resizing (HoTT book §10.5; the
  cubical library has `identityPrinciple` and `presentation`, not the full
  theorem). Its strength equals KP (Bachmann–Howard ordinal), below ML₁W, so
  no obstruction. It is intuitionistic and not an extension of `V♯`.
- **CZF + Pow.** Strength KP(𝒫) (Rathjen 2012), which proves Con(Z) since it
  builds V_{ω·2}; excluded by section 2.
- **KP (classical).** No strength obstruction (KP ≡ ID₁). But neither
  predicative route reaches it: the sheaf route lacks Union, the ¬¬ route
  lacks Δ₀-Collection (needs the double-negation shift over an index type).
  **Conjecture:** a predicative classical KP model is not obtainable from V♯
  by these methods; I have no proof of impossibility.
- **Z with bounded separation (Mac Lane without choice).** Contains S₀;
  excluded by section 2.
- **ZF over classes.** Reading "set" as a level-ℓ class `V♯ → hProp ℓ` does
  not help: the class of all subclasses of a class is not a class at the same
  level, which is again the resizing gap, and the strength argument is
  indifferent to the reading.

### 4.5 The forcing branch

Its machinery is a transfer from a ground M that already satisfies ZFC
(`OrdinaryZFC` structures; power set of the extension from the ground's power
set of names; Boolean values only for definable predicates via ground
Separation). Nothing in it creates a power set or a presentation from nothing.
Ported to V♯ it would need `Ωr` for the same reasons the book does.
**Verdict: no help for this question; unchanged value for independence results over a ground.**

## 5. Probes

Directory `dev/resizing/predicative-probe/`. Compiler
`_build/outcrop-agda/bin/outcrop-agda` (Agda 2.8.0), flags
`--no-libraries --safe --cubical --guardedness --no-import-sorts -WnoUnsupportedIndexedMatch`,
`GHCRTS="-A64m -I0 -M8g"`, `timeout 900`. Book sources are read from a copy of
the staged tree `_build/typecheck/src` placed in the session scratchpad, so
that no interface is written into `src/`; the wrapper is `check.sh`. Agda
wrote the probe interfaces to `_build/2.8.0/agda/dev/resizing/predicative-probe/`
(the closest `.agda-lib` root is the repository root); they are ignored build
artifacts and were removed after the final run. One run overlapped with
another agent's `agda` process (two processes machine-wide, within the cap).

| File | Content | Expected | Exit |
|---|---|---|---|
| `LocallySmall.agda` | bisimulation `_~_ : V♯ → V♯ → Ω₀` by HIT recursion; `≡≃~` (local smallness); `∈-small` (membership is a small ¬¬-stable proposition) | pass | 0 |
| `Extract.agda` | `extract♯`: unique sheaf-existence extracts into any sheaf, no `Resizing` (contrast `Classical.extract`) | pass | 0 |
| `PresentationNeedsResizing.agda` | `Mem {∅,{∅}} ≃ Ω₀`; `smallMembers→Ω¬¬Resizing` | pass | 0 |
| `Corollary.agda` | `ΩResizing (ℓ-suc ℓ) ℓ → isEssSmall Ω₀` via `V.Presentation.small` | pass | 0 |
| `Separation0.agda` | `separate : (V♯ → Ω₀) → V♯ → V♯` by recursion, with `separate→`, `separate←` | pass | 0 |
| `PowerUniverseError.agda` | naive `𝒫 (sett X ix) = sett (X → hProp ℓ) …` | fail | 42: `Type (ℓ-suc ℓ) != Type ℓ when checking that the expression X → hProp ℓ has type Type ℓ` |
| `SetOmegaData.agda` | `data Vω : Setω` over all levels | pass | 0 |
| `SetOmegaPath.agda` | `Eq x y = x ≡ y` on `Vω` | fail | 42: `Typeω != Type _ℓ_2` |

Logs with timings are in `logs/`; `logs/summary.txt` is the final sequential run.

Reading of the two positive theorems:

- `LocallySmall.locallySmall : (x y : V♯) → Σ[ Q ∶ hProp ℓ ] ((x ≡ y) ≃ ⟨ Q ⟩)`.
  The relation is `Ω₀`-valued (`hProp♯ ℓ ℓ`, i.e. ℓ-propositions null for
  dense ℓ-propositions, which at equal levels are exactly the ¬¬-stable ones:
  `stable₀`, `stable→null`). The proof follows the HoTT book and
  `Cubical.HITs.CumulativeHierarchy`, with the `glue`/`sep` constructors handled
  by `glueHProp♯`/`sepHProp♯` and a local recursion on `∥_∥♯[ ℓ ]` for the
  `seteq` case. Consequence: `z ∈ᵗ sett X ix ≃ ¬¬ Σ[ x ∶ X ] ⟨ ix x ~ z ⟩`.
- `PresentationNeedsResizing.smallMembers→Ω¬¬Resizing : isEssSmall (Mem two) → isEssSmall Ω₀`.
  The map `Ω₀ → Mem two` glues `{∅}` and `∅` over the dense proposition
  `Q ∨ ¬Q` (`Base.InternalClassical.decProp`); the inverse is `∅ ∈ z`,
  small by probe 1. So "members of a set are small", which the book proves as
  `V.Presentation.small` from `Ωr`, is itself a resizing principle
  (Ω¬¬-resizing in the sense of de Jong–Escardó). This is the exact point at
  which `⋃_`, `sucV`, `separate` and `𝒫V` in `V.Constructions` consume `Ωr`.

## 6. Recommendations

1. **Do not pursue a resizing-free ZF.** Under (H) it is impossible, and
   without (H) it would amount to proving that Cubical Agda is as strong as
   second-order arithmetic. Keep `ΩResizing (ℓ-suc ℓ) ℓ` as the single named
   assumption; it is cheap, well understood, and the probes show it is spent
   exactly on presentations and on the internal excluded middle at level ℓ+1.
2. **If a weaker assumption is wanted,** the natural candidate is
   *Ω¬¬-resizing at level ℓ* (`isEssSmall Ω₀`), which `Corollary` shows is
   implied by `Ωr`, is implied by LEM ℓ (Ω₀ ≃ Bool), and is exactly what small
   presentations need. Whether it also suffices for `small`, for
   `null→stable` at level ℓ+1 (internal LEM) and hence for `V⊨ZF` is open; the
   power set still needs the subset classifier small, which Ω¬¬-resizing
   provides (`X → Ω₀` is then small). I conjecture `V⊨ZF` follows from
   Ω¬¬-resizing alone; this would be a genuine weakening worth a short study.
3. **If a resizing-free development is wanted for its own sake,** target CZF
   in the plain hierarchy (known), or the fragment of section 4.4 in `V♯`.
   Probes 1, 5 and `Extract` are reusable there: local smallness, Δ₀-separation
   by `Ω₀`-predicates, and sheaf extraction. Expect no Union in `V♯` and no
   Replacement in the W-type route; a predicative classical KP model from `V♯`
   is open and I would not bet on it.
4. **For the forcing branch,** nothing changes: it is an extension of a
   ground that has ZFC, and its port to the sheaf foundation should take `Ωr`
   for the same reasons as `V.Model`.
