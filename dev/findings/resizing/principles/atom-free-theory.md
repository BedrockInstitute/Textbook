# The atom-free theory T₀ of the sheaf hierarchy

Status: 2026-10-14. Probes: [AtomFreeCollection.agda](../probes/AtomFreeCollection.agda),
[AtomFreeRecursion.agda](../probes/AtomFreeRecursion.agda), both `check.sh` exit 0
(6 s and 1 s with interfaces reused; 3 s and 4 s on their first runs) against the
staged source of `research/resizing` at `29e319f9`, whose Agda code is identical to
`src/` (only prose differs in five `Base` chapters). Background:
[stable-reading.md](stable-reading.md), [presentations-and-union.md](presentations-and-union.md),
[description-and-replacement.md](description-and-replacement.md),
[predicative-constructible.md](predicative-constructible.md),
[../obstructions/resizing-free-zf.md](../obstructions/resizing-free-zf.md),
[../obstructions/nullified-v.md](../obstructions/nullified-v.md).

## Question

Which set theory does `V♯` satisfy with no assumption at all (no `Description`,
no `Ω♯Resizing`, no `StableResizing`, no LEM), compared axiom by axiom with
Kripke-Platek set theory KP and KPω? The tier table of 2026-10-08 called this
tier T₀ and listed its axioms in the sheaf reading; the expectation to test was
"KP minus Union, and probably minus Δ₀-Collection". Both readings of truth are
treated: the stable reading (`Ω♯ (ℓ-suc ℓ)`, `∃ = ¬¬Σ`, the book's official
logic) and the strong reading (`Ω♯⁺ ℓ`, `∃ = ∥ Σ ∥♯[ ℓ ]`).

Conventions. An axiom "holds" when its record form of `FOL.ZFModel` is proved
(`isContr (SetOf Q)` for the set-existence axioms, which is the internal `∃!`
once extensionality holds); for Collection, whose set is not unique, the
internal form is used, `¬¬ Σ b` in the stable reading and `∥ Σ b ∥♯` in the
strong one. [C] names a probe lemma or a `src` theorem; [E] names the model or
the principle an axiom would imply; [L] is literature. Counts: 2 probes, 24
checked lemmas, 0 expected failures, 0 postulates.

## Prior work

Searched first: `src/`, `dev/findings/`, the probes and the prototype, the
cubical library's `Cubical.HITs.CumulativeHierarchy`, then the literature.
What was found, and what decides a cell without a new probe:

- The HoTT book, Theorem 10.5.8 (label `thm:VisCST` in `setmath.tex`): `V`
  satisfies extensionality, empty set, pairing, infinity, union, function set,
  ∈-induction, replacement for functions `r : V → V`, and separation for
  `U`-small predicates; Corollary 10.5.9 gives Δ₀-separation. On collection the
  text says: "We do not know whether either of these axioms [strong collection,
  subset collection] holds in our model (V, ∈), but it seems unlikely" [L].
- The cubical library (`Cubical.HITs.CumulativeHierarchy.{Base,Properties,Constructions}`,
  cubical 0.9): `extensionality`, `∅`, `⋃_` (`union-ax`), pairing, `ω`
  (`infinity-ax`), `⁅_∣_⁆` (`replacement-ax`, for `r : V ℓ → V ℓ`), `⁅_∶_⁆`
  (`separation-ax`, for `ϕ : V ℓ → hProp ℓ`), the monic presentation `⟪_⟫` and
  the eliminator `elim` into an arbitrary family `B : V ℓ → Type ℓ'`. No
  collection, no function set, no formula syntax [C, by reading the library].
- Gylterud 2018, Section 7: with existentials read as Σ-types, strong
  collection holds for `V⁰` (Prop. 7.1, and strong replacement entails it,
  Remark 7.2); with truncated existentials it needs the "Collection Principle
  for a universe" (Def. 7.3, Prop. 7.4), an extra principle about the universe;
  "interpreting the existential quantifier as the truncated ∃, the assumptions
  become too weak to work with" [L]. Gylterud and Stenholm 2023 generalize
  empty set, tupling, restricted separation, replacement, union, exponentiation,
  infinity and foundation to higher levels; collection is not among the
  generalized axioms in the parts read [L].
- Aczel and Gambino 2006, Theorem 5.17: the double-negation interpretation of
  `ML(COLL⁻) + REM` is sound; for `ML(COLL)` (collection included) it needs
  (DNSP), "the double negation local operator is set-presentable" [L]. This is
  the literature's form of the gap found below: under a ¬¬ reading, collection
  costs a shift principle.
- Spitters, slides "presentation sets": "From pure HoTT we do not (seem to)
  obtain the collection axiom from AST. Idea: add such an axiom based on a
  sheaf-stable version of the presentation axiom" [L]; Eleftheriadis 2021: `V`
  models ZF⁻ in HoTT + propositional resizing, ECST without, IZF and CZF only
  with LEM [L].
- Lubarsky, IKP and friends, Section 2: classical KP is empty set, pairing,
  union, extensionality, foundation as a schema, Δ₀-separation and
  Δ₀-collection (Δ₀-bounding); IKP replaces foundation by ∈-induction for all
  formulas, and Infinity is adjoined in the strong form that axiomatizes ω;
  two equivalent axiomatizations replace Δ₀-collection by Σ-collection or
  Σ-reflection [L]. Matthews and Rathjen 2024, Def. 2.5: IKP is
  extensionality, empty set, pairing, unions, strong infinity, set induction,
  Σ₀-separation, Σ₀-collection; Σ-Reflection (Thm. 2.8), Σ-Strong Collection
  (2.9) and Σ-Recursion (2.10) are provable in IKP without infinity;
  Δ-Separation is not derivable intuitionistically; footnote 1: Barwise omits
  Infinity and writes KPI or KPω for KP with it, and Mathias formulates KP with
  Π₁-Foundation only [L].
- The definitions of Mathias's weak systems, quoted from arXiv:2608.23398 (which
  attributes them to Mathias 2006, "Weak systems of Gandy, Jensen and Devlin";
  Mathias 2001 and 2006 themselves were not reachable during this check): `S0`
  is extensionality, empty set, pair, union and difference; `ReR₀ = S0 +
  Δ₀-Replacement`; `ReR = ReR₀ + Π₁-Foundation`; `KP = ReR` with
  Δ₀-Replacement replaced by Δ₀-Separation and Δ₀-Collection; `KP⁻` is KP with
  set foundation in place of Π₁-Foundation. Zarach 1996 gives a model of
  `ReR + Replacement` that is not a model of KP: Replacement does not yield
  Δ₀-Collection over that base [L]. McKenzie 2019 studies `M + Πₙ-Collection`
  over a base `M` that contains union, Δ₀-separation, power set and infinity
  [L].
- Repository results reused without re-proof: the ledger of `V.Model`
  (`extensionalZ`, `foundationZ`, `emptyZ`, `pairZ`, `separationΔ₀`,
  `infinityZ`, `separationZ₀`, `replacementZ`, `Lift₀.unionZ`, `presentation`),
  `V.Hierarchy.∈-induction` and `∈-rec`, `UnionJP` (Union ⟺ JP ⟺ BP, the free
  unions, `AC♯`), `ImageShiftForms` (I1, I2, I4, `Collection⁺`,
  `collection→imageShift`), `ReplacementGap` (`DNS♯`, R2), `DataImageShift`
  (bounded extraction), `StrongReadingV` (the free axioms and the free
  Replacement of the strong reading, S4), `ImageShiftOnly` (G1 to G3),
  `NullifiedV` (`Shift`), models K, K′ and F.

Not found anywhere: a treatment of KP without the union axiom, or a named
fragment matching T₀; a model refuting Δ₀-Collection for a ¬¬-sheaf hierarchy;
a proof of Collection for the HoTT-book `V` with truncated existentials.

## The table

Columns: T₀ in the stable reading; T₀ in the strong reading; the HoTT-book `V`
(cubical library and HoTT book, no assumption); KP (Barwise), with KPω = KP +
Infinity. "Axiom" marks an axiom of KP; "theorem" a theorem of KP.

| Axiom | T₀, stable reading | T₀, strong reading | HoTT-book `V` | KP |
| --- | --- | --- | --- | --- |
| Extensionality | holds [C, `V.Model.extensionalZ`] | holds [C, `V.Hierarchy.extensionality`, `StrongReadingV` S4] | holds [C, library `extensionality`] | axiom |
| Empty set | holds [C, `emptyZ`] | holds [C, `StrongReadingV` S4] | holds [C, `∅`, `∅-empty`] | axiom (or from separation) |
| Pairing | holds [C, `pairZ`] | holds [C, `StrongReadingV` S4] | holds [C, `PairingSet`] | axiom |
| Infinity (numerals and ω) | holds [C, `infinityZ`, `numeral-zero`, `numeral-suc`] | holds [C, `StrongReadingV` S4] | holds [C, `ω`, `infinity-ax`] | not in KP; axiom of KPω |
| Δ₀-Separation (all Δ₀ formulas, variable bounds included) | holds [C, `separationΔ₀`, through `Δ₀-small` and `agreeΔ₀`] | holds [C, `Δ₀-small` with `separate₀`; the two readings agree on Δ₀ formulas, `agreeΔ₀`] | holds [C, library `separation-ax` for `V → hProp ℓ`; HoTT book Cor. 10.5.9] | axiom |
| Separation by every predicate with a small truth value | holds [C, `separationZ₀`] | holds [C, `V.Hierarchy.separate₀`] | holds [C, `separation-ax`] | not stated (Δ-Separation is a theorem) |
| Foundation: ∈-induction | holds for every stable predicate [C, `AtomFreeRecursion.∈-induction⁺`] and every predicate null at ℓ [C, `∈-induction`]; `Foundation` of the record [C, `foundationZ`] | holds for every predicate null at ℓ, so for every formula [C, `∈-induction`, `foundationV`] | holds for every type family [C, library `elim`; HoTT book 10.5.8 (vii)] | axiom schema (Π₁ in Mathias, all formulas in Barwise) |
| Union | not provable [E]: equivalent to joint presentations `JP` and to `BP` [C, UnionJP]; `Ω♯r → Union` [C, `Lift₀.unionZ`]; the unions of bounded families, subsets, transitive sets, finite index types hold [C, UnionJP]; see F10 | the same statement [C, UnionJP] | holds [C, `⋃_`, `union-ax`] | axiom |
| Δ₀-Collection | open; holds from `DNS⁺ X` at every set presented over `X` [C, `DNS⁺→Coll⁺`], free for finitely presented sets [C, `DNS⁺-prop`, `-⊤`, `-⊥`, `-⊎`, `-Σ`]; bounded witnesses trivial [C, `boundedColl⁺`]; implies the Σ₁ instances of `DNS♯` [C, `Coll⁺→DNS♯Σ₁`]; `sr ∧ Collection⁺ → ImageShift` [C, ImageShiftForms I4]; no model refutes it [E] | open; holds from sheaf choice `AC♯ X` [C, `AC♯→Coll♯`], free for finitely presented sets [C, UnionJP `AC♯-*`]; bounded trivial [C, `boundedColl♯`]; equivalent, for Δ₀ relations, to a joint small bound of the witnesses [C, `Coll♯→bound`]; no model refutes it [E] | open: "seems unlikely" [L, HoTT book]; with Σ-existentials it holds [L, Gylterud Prop. 7.1]; with truncated ones it needs the collection principle for `U` [L, Def. 7.3] | axiom |
| Replacement, values given as data | holds [C, `replacementZ`; `ImageShiftForms.dataReplacement⁺`; `AtomFreeRecursion.Image`] | holds [C, `StrongReadingV.replacementZ`] | holds [C, `replacement-ax` for `r : V → V`] | theorem (from Δ₀-Collection and Σ-Reflection) |
| Replacement schema, internal `∃!` hypothesis | open: equivalent to `ImageShift` [C, I1]; `Description`, `DNS♯`, `nr` each suffice [C]; bounded values from `sr` [C, I4]; see F1 | holds, for every formula [C, `StrongReadingV` S4: `replacement-from-data (sheafExtracts isSheafV♯)`; `ImageShiftOnly.Orthodox.orthodox→data`] | holds for functions; the schema with truncated `∃!` extracts because `V` is a set [E, by reading] | theorem |
| Σ-Reflection | open, equivalent to Δ₀-Collection [L, Barwise I.4.3 and the converse instance]; single-existential instances trivial [E] | the same | the same | theorem |
| Δ-Separation | open; follows from one instance of Δ₀-Collection in the strong reading, from the stable one only up to `¬¬` [E, below]; free when the Δ predicate has a small truth value [C, `separationZ₀`] | open, from one instance of Δ₀-Collection [E] | open | theorem |
| Σ-Recursion along ∈ | holds into every family of ℓ-sheaf sets [C, `V.Hierarchy.∈-rec`, `∈-rec-eq`], with image-collecting steps [C, `AtomFreeRecursion.rec`, `rec-eq`, `rec≡id`]; not into `ℕ` or `Type ℓ`, not with Union steps | the same | holds into every type [C, library `elim`] | theorem (Barwise I.6; needs Δ₀-Collection and Union) |
| Power set, full Separation | consume `Ω♯r`, `sr` [C, ledger]; not provable under (H) [E, resizing-free-zf.md] | the same | no [L] | not in KP |

Counts: of the 7 axioms of KPω (extensionality, foundation, pairing, union,
Δ₀-separation, Δ₀-collection, infinity), T₀ proves 5 in both readings, Union is
not provable as far as known, and Δ₀-Collection is open with its lower and
upper bounds located; of the theorems of KP listed, Replacement by data and
Σ-Recursion hold, the Replacement schema holds in the strong reading and is
`ImageShift` in the stable one, Σ-Reflection and Δ-Separation are open with
Δ₀-Collection. The HoTT-book `V` differs from T₀ in exactly one row of the
seven, Union, and agrees on the open status of Collection.

## The axioms, one by one

### Extensionality, empty set, pairing, infinity, Δ₀-separation

All in `src`, with no assumption. `V.Model.V⊨ZF₀ : isZF₀Model` at `𝒮̄ᵥ` with
`stableTruth` collects `extensionalZ`, `foundationZ`, `emptyZ`, `pairZ`,
`separationΔ₀`, the numerals and `infinityZ`. The strong reading has the same
proofs at `𝒮̃ᵥ` with `sheafTruth` (`StrongReadingV`, "the free axioms are the
sheaf-reading proofs of V.Model at 823f7357"). `separationΔ₀` goes through
`Δ₀-small` (every Δ₀ formula, with constants and variable bounds, has a small
truth value in the sheaf reading) and `agreeΔ₀` (on Δ₀ formulas the two
readings imply each other), so Δ₀-Separation is the same statement in both
readings. `separationZ₀` and `separate₀` separate by any predicate with a
small truth value, syntactic or not; this is more than KP's Δ₀-Separation and
less than Δ-Separation.

### Union

The exact statement is in [presentations-and-union.md](presentations-and-union.md):
`Union ⟺ JP ⟺ BP` [C, UnionJP], where `JP` asks for a sheaf-mere joint
presentation of every small family `X → V♯`. The record form in the stable
reading (`Model.Union` at `stableTruth`) is the same set-existence statement,
because the union class `∃ y ∈ a. x ∈ y` is Δ₀ and the readings agree there.
What holds with no assumption [C, UnionJP]: the union of every bounded family,
every set of subsets of a fixed set, every transitive set (so every ordinal),
every subset of a set with a union, every set of members of `{∅, {∅}}`, every
set indexed by a proposition or a two-element type. The union of a set whose
presentation is given as data is `V.Constructions.⋃ᶠ` (stated under `Ω♯r`, but
the construction itself only uses the given index types). Not provable [E]: F10
records the assessment and the candidate model (Swan's cubical sets under
Brouwer's principle); no proof that Union implies a known unprovable principle
is at hand either, so the mark is [E] for "not provable", not a refutation.

### Δ₀-Collection

Statement at a set `a` for a relation `φ`, in the probe's two forms:

```agda
Coll♯ a φ = ((x : V♯) → x ∈ᵗ a → ∥ Σ[ y ∶ V♯ ] φ x y ∥♯[ ℓ ])
          → ∥ Σ[ b ∶ V♯ ] ((x : V♯) → x ∈ᵗ a → ∥ Σ[ y ∶ V♯ ] (y ∈ᵗ b) × φ x y ∥♯[ ℓ ]) ∥♯[ ℓ ]
Coll⁺ a φ = ((x : V♯) → x ∈ᵗ a → ¬¬ (Σ[ y ∶ V♯ ] φ x y))
          → ¬¬ (Σ[ b ∶ V♯ ] ((x : V♯) → x ∈ᵗ a → ¬¬ (Σ[ y ∶ V♯ ] (y ∈ᵗ b) × φ x y)))
```

A Δ₀ formula is a small-valued relation (`Δ₀-small`), `SRel = V♯ → V♯ → Ω♯ ℓ`.
Results [C, AtomFreeCollection]:

1. Bounded witnesses (`∃ y ∈ c`) make both forms trivial, with `b = c`
   (`boundedColl♯`, `boundedColl⁺`). The HoTT-book device of indexing the
   collecting set by the total space `Σ_{i : X} Σ_y φ` is not available for
   unbounded `y`, since `Σ_y` ranges over `V♯` at level `ℓ+1`, and is not
   needed for bounded `y`. So the whole content of the axiom is in the
   unbounded witnesses.
2. Strong reading: sheaf choice over the index type suffices,
   `AC♯ X → Coll♯ (sett X ix) φ` for every relation `φ` (`AC♯→Coll♯`), where
   `AC♯ X = (A : X → Type (ℓ-suc ℓ)) → ((x : X) → ∥ A x ∥♯[ ℓ ]) → ∥ ((x : X) → A x) ∥♯[ ℓ ]`
   of UnionJP. `AC♯` holds for propositions, `⊤`, `⊥`, `⊎` and `Σ` [C,
   UnionJP], so Collection holds at every finitely presented set, in
   particular at every pair and at every set indexed by a decidable finite
   type. `AC♯ X → DNS X` [C, UnionJP], and DNS over `ℕ` fails in sheaves on ℚ
   [E, nullified-v.md], so this route stops at `X = ℕ`, that is, at `ω`.
3. Stable reading: the sufficient condition is not `AC♯` but the double
   negation shift for families of types one level up,
   `DNS⁺ X = (A : X → Type (ℓ-suc ℓ)) → ((i : X) → ¬¬ A i) → ¬¬ ((i : X) → A i)`
   (`DNS⁺→Coll⁺`), because the hypothesis of `Coll⁺` gives each witness only
   up to `¬¬`, and `¬¬ A → ∥ A ∥♯[ ℓ ]` fails for `A` at level `ℓ+1` (the level
   gap of resizing-free-zf.md). `DNS⁺` is free over propositions, `⊤`, `⊥`,
   `⊎` and `Σ` (`DNS⁺-prop`, `DNS⁺-⊤`, `DNS⁺-⊥`, `DNS⁺-⊎`, `DNS⁺-Σ`), so the
   finitely presented sets are covered in this reading too. `AC♯ X` and
   `DNS⁺ X` are not compared: neither direction is proved, and the two
   readings' hypotheses are incomparable (`∥ A ∥♯ → ¬¬ A` only).
4. Lower bound in the stable reading: Collection for a small-valued relation
   at `sett X ix` implies the instance of `DNS♯` (ReplacementGap) at the Σ₁
   family `P i = ∥ Σ[ y ∶ V♯ ] ⟨ φ (ix i) y ⟩♯ ∥♯` (`Coll⁺→DNS♯Σ₁`, `nullΣ₁`):
   under a collecting set presented over `W` each witness exists `¬¬` inside
   the small type `Σ[ w ∶ W ] ⟨ φ (ix i) (iw w) ⟩♯`, and `¬¬` of a small type
   is its sheaf truncation (`¬¬→∥∥♯₀`). These Σ₁ propositions are null at `ℓ`,
   at level `ℓ+1`, and have no small copy in general; the DNS♯ instances at
   families with small copies are trivial (`null→stableˢ`), so the content of
   `DNS♯` is exactly at families like these.
5. Strong reading, small-valued relation: Collection is the joint small
   bounding of the witnesses (`Coll♯→bound`): from `∀ i. ∥ Σ y. φ (ix i) y ∥♯`,
   sheaf-merely one `W : Type ℓ` with `iw : W → V♯` such that every
   `∥ Σ w. φ (ix i) (iw w) ∥♯` holds. This is the shape of Σ-Reflection in KP
   and the shape of `JP` for Union, with witnesses in place of presentations.

Position. In the stable reading the chain is
`DNS⁺ X → Coll⁺ (sett X ix) → DNS♯ at Σ₁ families over X`, and
`sr ∧ Collection⁺ → ImageShift` [C, ImageShiftForms I4] places full
Collection⁺ above the Replacement schema under `sr`. What the models say [E]:
model K refutes `DNS♯` but validates Collection⁺ (its `V♯` is the constant
`ΔV`, and a bound exists by the external choice of the metatheory) and its Σ₁
instances (Δ₀ truth values on constant sets are constant); every Grothendieck
topos model validates `nr`, hence `DNS♯` (`nr→dns`) and Collection; so no
model of this directory refutes Δ₀-Collection in either reading, and a
refutation needs a predicative model (Swan's cubical sets under Brouwer's
principle, F10, is the candidate). No proof is known either; the known routes
to Collection in the literature all pay the shift: Aczel's type-theoretic
choice (Σ-existentials, Gylterud Prop. 7.1), DNSP for the double-negation
interpretation (Aczel and Gambino Thm. 5.17), the collection principle for the
universe (Gylterud Def. 7.3), a sheaf-stable presentation axiom (Spitters).
Assessment: not provable, 80 %, for the same reason as `DNS♯` at `X = ℕ`; the
strongest forms that hold are items 1 to 3, the weakest form that is open is
Collection⁺ for a Δ₀ relation at `ω` with witnesses unbounded in `V♯`, whose
failure would be witnessed by a family of Σ₁ propositions over `ℕ`, each
irrefutable, with no `¬¬` of their conjunction.

The expectation "minus Δ₀-Collection" is therefore not refuted and not
confirmed: Δ₀-Collection is not a theorem of T₀ by any known argument, it is
bounded below by a DNS♯ fragment that no topos model refutes, and it is
recovered neither by Union (`Ω♯r`) nor by `Description` alone as far as known
(under `Ω♯r ∧ Description` it is a theorem of the internal ZF, by the soundness
of first-order logic for the stable semantics and Scott's trick, which the
stable reading carries [C, Scott.agda] with a rank function available only
under `Ω♯r`).

### Replacement

Three statements, which coincide in ZF and come apart here:

- Values given as data (`(x : S) → ⟨ x ∈ a ⟩ → isContr (Σ y. φ y x)`): free in
  both readings, `V.Model.replacementZ` [C, src], `dataReplacement⁺` for a
  predicate in place of a formula [C, ImageShiftForms I2], and
  `AtomFreeRecursion.Image` for a function on the members, proved from the mere
  presentation and a `subst` along the presentation path [C]. This is the
  HoTT-book replacement for `r : V → V`, member-wise.
- The schema with the internal `∃!` hypothesis: in the strong reading it is
  free for every formula, because `V♯` is an ℓ-sheaf and a sheaf-mere unique
  witness is data (`sheafExtracts isSheafV♯`, `replacement-from-data`;
  `StrongReadingV` S4; `ImageShiftOnly.Orthodox.orthodox→data`) [C]. In the
  stable reading it is `ImageShift` [C, I1], which `Description`, `DNS♯` and
  `nr` each imply and which is open without them (F1); its bounded instances
  follow from `sr` [C, I4].
- Collection: above.

So "Δ₀-Replacement versus Σ-Replacement" is not where the line runs: the line
runs between a hypothesis given as data (free) and an internal `∃!` (free in
the strong reading, `ImageShift` in the stable one), independently of the
complexity of `φ`. Note that `ImageShiftForms.Replacement⁺` quantifies over
arbitrary stable relations, while the first-order schema quantifies over
formulas with set parameters; `schema` is the instance, and the converse for
formulas only is not recorded.

### Foundation

`V.Hierarchy.∈-induction : (Z : V♯ → hProp ℓz) → ((x : V♯) → isNull ℓ (Z x)) → step → ∀ x. ⟨ Z x ⟩`,
for every level `ℓz`: every predicate null at `ℓ`. This covers every formula
of the sheaf reading (valued in `Ω♯⁺ ℓ`) and, through `stable→null`, every
stable predicate, so every formula of the stable reading
(`AtomFreeRecursion.∈-induction⁺`, `Z : V♯ → Ω♯ (ℓ-suc ℓ)`) [C]. Not covered:
predicates that are neither null nor stable, for instance type families with
data; the reason is that the accessibility is the sheafified `Acc♯`
(`Base.SheafAccessibility`), whose `glue` constructor must be eliminated into
a null target. The record's `Foundation = Sheafified.WellFounded♯ _∈ᵗ_ ℓ` is
`foundationZ` [C]. Compared with KP: Barwise's foundation schema is for all
formulas, Mathias's for Π₁; T₀ has it for all formulas of either reading, and
in addition for every null or stable predicate, which is more than a schema
(classes rather than formulas). Compared with the HoTT-book `V`: its `elim`
into arbitrary families is stronger on the target, the price of the
sheafification.

### Σ-Recursion

The HIT gives `∈-rec` into any family `Y : V♯ → Type ℓy` of ℓ-sheaf sets
(`setY`, `sY`), with the computation law `∈-rec-eq` (module at line 657 of
`V.Hierarchy`, built on `Sheafified.Rec`). With `Y x = V♯` and the
image-collecting step, `AtomFreeRecursion.rec : V♯ → V♯` satisfies
`rec x ≡ Image.image x (λ y _ → rec y)` (`rec-eq`) and `rec x ≡ x` (`rec≡id`,
by ∈-induction on the null predicate `rec x ≡ x` and extensionality) [C]. So
Σ-Recursion is available with no assumption for every step whose set-forming
operations are pairing, Δ₀-separation and images of data, which is the
rudimentary closure minus union. Exact restrictions: no recursion into a
target that is not an ℓ-sheaf set (`ℕ`, `Type ℓ`, the index types of `TreeL`;
a finite-rank function into `ℕ` does not exist on `V♯`, only into `ℕ♯`-like
sheaves or `Ω`-valued predicates); no step using Union (transitive closure
`TC(x) = x ∪ ⋃ TC[x]`, rank `⋃ (rank[x] + 1)`), so the two standard examples
of KP's Σ-Recursion theorem are exactly the ones that fall with Union, and they
return under `Ω♯r` (`V.Rank`, `StrongReadingV` S1). The HoTT-book `V` recurses
into any type through the monic presentation, which is a function out of the
members and is what `Ω♯r` restores (`presentation`).

### Σ-Reflection and Δ-Separation

Σ-Reflection (`∃ y φ ↔ ∃ a φ^a` for Σ formulas) is equivalent to
Δ₀-Collection over the base: Barwise I.4.3 derives it, and the instance at
`∀ x ∈ a ∃ y φ` is Δ₀-Collection. Its single-existential instances are trivial
(`a = {y}` by pairing, and Δ₀ formulas relativize to themselves). So its status
is that of Δ₀-Collection, open. Δ-Separation (`{x ∈ a : φ}` for `φ` both Σ₁ and
Π₁) follows in KP from one instance of Δ₀-Collection applied to
`∀ x ∈ a ∃ y (φ₀ ∨ ψ₀)` and then Δ₀-Separation [L, Barwise I.4.5]. In T₀ [E, by
reading the probes]: in the strong reading the same argument goes through, the
collecting set being sheaf-merely presented and the goal `isContr (SetOf Q)`
null, with the small copy from `Δ₀-small` of the bounded formula; in the stable
reading the instance of `Coll⁺` yields the collecting set only under `¬¬`, so
the conclusion is `¬¬ SetOf Q` and the set itself needs extraction, which is
`Description` in general and `boundedExtraction` from `sr` when a bound is at
hand. The free fragment is separation by every predicate with a small truth
value (`separationZ₀`), which covers the Δ predicates whose two definitions
have bounded witnesses. Whether some Δ₁ predicate on `ω` fails to have a small
truth value in T₀ is open; by strength it cannot be excluded (Δ¹₁-comprehension
for stable propositions has the strength of ACA₀ by the Barwise-Schlipf
conservation, below everything in this directory), and no model separates it.

## Naming the theory

Write `T₀♯` for the strong reading and `T₀⁺` for the stable one. In the
vocabulary of Barwise, Lubarsky and Mathias:

- `T₀♯ ⊇` extensionality, empty set, pairing, difference and Δ₀-separation,
  infinity (strong form, with the numerals), ∈-induction for all formulas and
  all null classes, the full Replacement schema, data Replacement, Σ-Recursion
  into sheaves; it lacks Union and has Δ₀-Collection open. This is Mathias's
  `S0` minus Union, plus Δ₀-Separation, Replacement, Infinity and full
  ∈-Induction: "`ReR` plus Infinity, with full Replacement and full
  ∈-Induction, minus Union", or "KPω minus Union, with Δ₀-Collection replaced
  by Replacement". It is not one of the named fragments: every named one (KP,
  KP⁻, KPω, KPI, ReR, ReR₀, S0, M, the Gandy-Jensen and Devlin systems, IKP,
  CZF⁻) contains Union. Zarach's model of `ReR + Replacement` that fails KP
  shows that restoring Union would not by itself make the Replacement schema
  yield Δ₀-Collection [L], which matches the ledger: Collection is not a
  theorem of T₁ᵃ by any known argument either.
- `T₀⁺` is the same theory with the Replacement schema weakened to its data
  form (the internal schema is `ImageShift`), and with classical first-order
  logic free (`classical`, StableLogic). So `T₀⁺` is a classical theory below
  KPω in three places (Union, Δ₀-Collection, Replacement schema), `T₀♯` an
  intuitionistic one with Δ₀ excluded middle (small truth values are stable)
  below IKPω in two.
- Both contain, in the terminology of Mathias's weak systems, everything of
  `S0 + Δ₀-Separation + Infinity + ∈-Induction` except Union, and this is the
  exact statement: "KP minus Union, and minus Δ₀-Collection" is correct as a
  list of what is missing, with Δ₀-Collection open rather than refuted, and
  incomplete as a list of what is present (Infinity, full ∈-Induction,
  separation by small-valued classes, data Replacement, and in the strong
  reading the Replacement schema, are all present, and KP has none of the last
  three as axioms).

Strength: all of T₀ is proved in Cubical Agda with no axiom, so under
hypothesis (H) of resizing-free-zf.md it is below Z₂; this is consistent, since
KP without Union and Collection has no known strength above arithmetic, while
each resizing atom already interprets Z₂ [C, SealedUniverse].

## Consequence for F12 (TreeL)

The predicative constructible hierarchy of [predicative-constructible.md](predicative-constructible.md)
carries its index types as data (`V₀` is a W-type over `Type ℓ`), so Union is a
construction there (`⋃₀`), and its argued fragment "T₀ + Union +
Δ₀-Replacement" on `isL₀` recovers the first missing piece. It does not recover
the second: the logic of `_⊨₀_` has `∃₀ = ¬¬Σ` over index types, and Collection
for an unbounded existential over `V₀` is the same shift problem as above, now
over the index type of the tree; with Σ-existentials (Aczel's reading) it would
be free (Gylterud Prop. 7.1), but that is not the book's logic, and Gambino's
names model keeps Collection only from the metatheory's Collection
(presentations-and-union.md). So TreeL recovers exactly one of the two missing
pieces of KP, Union, and the argued fragment is "KPω minus Δ₀-Collection with
Δ₀ excluded middle" on `isL₀`, which is also where F11's expectation
"Δ₀-Collection by the mere-presentation argument" stops: the mere presentation
gives the index type of the set, not the witnesses, and `Coll⁺→DNS♯Σ₁` shows
that the witnesses carry a shift. Lifting along `⌊_⌋` under `Ω♯r` adds nothing
on Collection.

## References

- Aczel, P. (1978). The type theoretic interpretation of constructive set theory. Logic Colloquium '77.
- Aczel, P., Gambino, N. (2006). The generalised type-theoretic interpretation of constructive set theory. JSL 71(1), 67 to 103. Theorem 5.17, (DNSP), Corollary 5.18.
- Barwise, J. (1975). Admissible Sets and Structures. Springer. Chapter I: KP, KPU, Σ-Reflection (I.4.3), Δ-Separation (I.4.5), Σ-Recursion (I.6).
- Eleftheriadis, I. (2021). The cumulative hierarchy in homotopy type theory. arXiv:2108.06348.
- Gambino, N. (2006). Heyting-valued interpretations for constructive set theory. APAL 137, 164 to 188.
- Gylterud, H. R. (2018). From multisets to sets in homotopy type theory. JSL 83(3). arXiv:1612.05468, Section 7 (Prop. 7.1, Remark 7.2, Def. 7.3, Prop. 7.4).
- Gylterud, H. R., Stenholm, E. (2023). Univalent material set theory. arXiv:2312.13024.
- Gratzer, D., Gylterud, H. R., Mörtberg, A., Stenholm, E. (2024). The category of iterative sets in homotopy type theory and univalent foundations. MSCS. arXiv:2402.04893.
- Lubarsky, R. (2002). IKP and friends. JSL 67(4). arXiv:1510.00463, Section 2.
- Mathias, A. R. D. (2001). The strength of Mac Lane set theory. APAL 110, 107 to 234. (Not reachable during this check; cited through arXiv:2608.23398 and Matthews and Rathjen, footnote 1.)
- Mathias, A. R. D. (2006). Weak systems of Gandy, Jensen and Devlin. In: Set Theory, Centre de Recerca Matemàtica 2003 to 2004, Birkhäuser. (Definitions of `S0`, `ReR`, quoted through arXiv:2608.23398.)
- Matthews, R., Rathjen, M. (2024). Constructing the constructible universe constructively. APAL 175(3), 103392. arXiv:2206.08283. Def. 2.5 (IKP), Thms. 2.8 to 2.10, footnote 1.
- McKenzie, Z. (2019). On the relative strengths of fragments of collection. MLQ. arXiv:1806.08500.
- Rathjen, M. (2005). Replacement versus collection and related topics in constructive Zermelo-Fraenkel set theory. APAL 136.
- Spitters, B. Presentation sets (slides). users-cs.au.dk/spitters/presentation_sets.pdf.
- Swan, A. (2019). Choice, collection and covering in cubical sets. HoTTEST seminar, 2019-11-06.
- Univalent Foundations Program (2013). Homotopy Type Theory. Section 10.5, Theorem 10.5.8, Corollary 10.5.9 and the remark on collection.
- Zarach, A. (1996). Replacement ↛ Collection. In: Gödel '96, Lecture Notes in Logic 6, 307 to 322. (Cited through arXiv:2608.23398.)
- arXiv:2608.23398 (2026). On a slight weakening of Kripke-Platek set theory. Definitions of `S0`, `ReR₀`, `ReR`, `KP`, `KP⁻`; Theorems 3.11, 3.31.
- The cubical library, `Cubical.HITs.CumulativeHierarchy.{Base,Properties,Constructions}`, cubical 0.9.
