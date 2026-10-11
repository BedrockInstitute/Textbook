# Tiered set theory: design study with probes

Design study, 2026-10-08, branch `research/resizing`, worktree `.worktrees/resizing` (HEAD `e78d6066` at the final run). Read-only outside `dev/resizing/tiered-design/`. Saved by the coordinator from the agent's hand-back (the harness blocked the agent's own write); the coordinator re-ran all seven probes against `src/` at `e78d6066`, all exit 0. The probe directory contains `check.sh`, seven `.agda` probes (882 lines) and `logs/` (per-file logs, `summary.txt`, `code-compare.txt`, and the `TreeL-*` bisect logs).

- **Machine-checked.** Every Agda claim marked so was typechecked with the pinned compiler (`--cubical --safe --guardedness`, no postulates, no holes); section 7.
- **Cited.** Rests on the literature in section 8.
- **Conjecture / argued.** My own assessment, not established here.

The prior studies `dev/resizing/predicative-probe/REPORT.md` and `dev/resizing/internal-resizing/REPORT.md` are assumed; their probes `LocallySmall`, `Extract`, `Separation0`, `SameLevel`, `InternalResizing`, `BoolSheaf`, `SharpResizing`, `SharpPresentation`, `SharpConstructions` are reused through `-i`.

## 1. Verdict and recommended tiers

The resizing-free tier is larger than the prior reports recorded, and the two halves of `ΩResizing♯ ℓ ⟺ NR × isEssSmall Ω₀` are *orthogonal* lifts over it. Two facts, both new and machine-checked, drive the design:

1. **Mere presentations are free.** `isPresented v = ∥ Σ X ix. sett X ix ≡ v ∥♯` is a null proposition, so `elimProp` proves it for every `v : V♯` (`MerePresentation.presented`). Whenever a goal is a null proposition, a set may be assumed to be a literal `sett X ix`. This is why Replacement (goal `isContr (SetOf Q)`) and Δ₀-Separation (goal "the truth value has a small code", which is null) are in T₀, while Union and Power Set, which need a *function* out of the members of every set, are not.
2. **`isEssSmall Ω₀` and `NR` lift independently.** Ω¬¬-resizing gives Union and Power Set (`SharpConstructions`); null resizing gives full Separation through the resizing-free separation recursion, with no presentation at all (`NRSeparation`). Their conjunction is `ΩResizing♯`, hence `isZFModel`.

Recommended tiers, for the book's structure `𝒮ᵥ` and record `isZFModel`:

| Tier | Assumption | Theory of `V♯` (Ω♯-valued, intuitionistic + Δ₀-LEM) | Status |
| --- | --- | --- | --- |
| T₀ | none | Ext, ∈-Induction (`WellFounded♯`), ∅, Pair, Infinity (book numerals), Δ₀-Separation (book syntax, all Δ₀ formulas), Separation by `Ω₀`-predicates, Replacement (book form, all formulas) | machine-checked: `V0Model.V⊨ZF₀` |
| T₁ᵃ | `isEssSmall Ω₀` | T₀ + Union + Power Set | machine-checked: `V1Lift.T₁.lift₁` |
| T₁ᵇ | `NR` | T₀ + Separation for all formulas + internal LEM at ℓ+1 | machine-checked: `NRSeparation`; prior `InternalResizing` |
| T₂ | `ΩResizing♯` (= T₁ᵃ ∧ T₁ᵇ) | ZF, the book's `isZFModel` | machine-checked: `V1Lift.V⊨ZF♯`, assembled from T₀ |

Recommended formal shape (section 4): a record `isZF₀Model` with the T₀ fields, a record `ZFLift` holding exactly the three remaining fields (Union, full Separation, Power), and `assemble : isZF₀Model → ZFLift → isZFModel`. The book's `isZFModel` and Origin's `V⊨ZF : ΩResizing (ℓ-suc ℓ) ℓ → isZFModel` are unchanged; the proof becomes `assemble V⊨ZF₀ (liftV (Ωr→Ω♯r Ωr))` (checked, `V1Lift.V⊨ZF`).

For L the picture differs (section 3). The book's construction of L is a T₁ᵃ construction: the definable power set and the stage union are functions out of the members of a set, which is exactly `isEssSmall Ω₀`. A resizing-free L must carry its own index types: it is indexed by ℓ-small well-founded relations and built in the tree hierarchy `V₀` (a W-type), with `Ω₀`-valued satisfaction. Probe `TreeL` (machine-checked, no parameter) builds that hierarchy, `𝒟₀`, the stages `L₀`, the class `isL₀`, and the Δ₀ absoluteness lemma on which its Δ₀-Separation rests. I recommend treating "predicative L" as a new bounded deliverable (T₀-L ⊨ a KP-like fragment), not a restructuring of the 94 existing L modules; those should migrate to the single weaker assumption `ΩResizing♯`, with an optional internal split into Ω₀r-only and NR-using modules (section 5).

## 2. T₀ for V♯

### 2.1 What holds, in which formulation (machine-checked unless marked)

- **Extensionality, ∈-Induction.** `extensionalV`, `foundationV : WellFounded♯` from `V.Hierarchy`, already parameter-free.
- **Empty set, Pairing.** `sett ⊥* _` and `sett (⊤* ⊎ ⊤*) …`, as in `V.Constructions`; those definitions never used `Ωr`.
- **Infinity.** The numerals cannot be `sucV` (needs `⟪ x ⟫`). `V0Model` uses Fin-indexed numerals, `# n = sett (Lift (Fin n)) (fin n ∘ lower)`, satisfying the book's `numeral-zero`/`numeral-suc` interface verbatim, and `ω = sett (Lift ℕ) (# ∘ lower)` with the book's `hasInfinity`.
- **Separation by Ω₀-predicates.** `Separation0.separate`, stated through `↑₀ : Ω₀ → Ω♯ ℓ`.
- **Δ₀-Separation in the book's formula form, all Δ₀ formulas including variable bounds.** `MerePresentation.Δ₀-small : Δ₀ φ → (γ : Vec S n) → hasSize ℓ ((γ ⊨ φ) .fst)` with no assumption: atomic formulas by `LocallySmall` (`∈-small`, `locallySmall`), connectives by the same-level lemmas (`∥∥♯≃¬¬`), and bounded quantifiers by reading the bound through its mere presentation, legitimate because "has a small code" is a null proposition (`nullSmall`). Then `separationΔ₀` by `Separation0`. The prior internal-resizing report argued this only under `isEssSmall Ω₀` (probe `Delta0Small` here checks that version too, through the real `⟪_⟫`); the assumption was unnecessary.
- **Replacement, the book's exact field.** `V0Model.replacementZ`: the goal `isContr (SetOf (Img a))` is a null proposition (`nullSetOf`), so `elimProp` reduces it to `a = sett X ix`, where the image is `sett X F` with `F x = fc (ix x) ∣ x , refl ∣♯ .fst .fst`. The prior predicative report listed Replacement as free on the strength of `extract♯` alone; the image set had not been constructed. It is now.

### 2.2 What does not hold, and whether the formulation matters

- **Union.** Blocked. `⋃ (sett X ix)` needs an index type `Σ x. (index of ix x)`, i.e. presentations of *all* members simultaneously; mere presentations do not assemble because `∥_∥♯` does not commute with `Π` over `X`. The weak Ω₀-valued form "∃♯ b. ∀ z. z ∈ b ↔ ∃ y ∈ a. z ∈ y" is *not* weaker: `SetOf Q` is a null proposition with a unique witness, so the sheaf existential extracts (`extract♯`). Union of a *family of presented sets*, `(X : Type ℓ) (Y : X → Type ℓ) (f : (x : X) → Y x → V♯) ↦ sett (Σ X Y) (uncurry f)`, is trivial and is what the T₀ L uses (`TreeL.⋃₀`). **Conjecture:** Union for all of `V♯` implies `isEssSmall Ω₀`; I have no proof and no strength obstruction applies (bounded Zermelo without Power Set is weak), so this is open.
- **Power Set.** Blocked by the prior strength argument (`predicative-probe`, section 2) and concretely by `PowerUniverseError`.
- **Full Separation.** Needs the truth values of unbounded formulas to be small, which is `NR` (`InternalResizing`: `NR ⟺ NS ⟺ IEM`).
- **Collection.** Not needed in this design, not probed. **Conjecture:** Δ₀-Collection holds in T₀ by the same mere-presentation argument; Strong Collection does not.

### 2.3 A known theory matching T₀

Classically, Ext + ∅ + Pair + Infinity + Δ₀-Separation + Replacement + ∈-Induction, without Union and Power Set, is not a named system. Closest relatives: KPω minus Union (KP has Δ₀-Collection rather than Replacement; Barwise 1975, **cited**) and Mathias's Z₀/MAC family (Δ₀-Separation; Mathias 2001, **cited**) minus Union and Power Set. Internally the logic is intuitionistic with excluded middle for Δ₀ formulas (`SameLevel.excluded-middle₀` on the Ω₀ code), so T₀ is an *intuitionistic* set theory with Δ₀-LEM, in the IKP/CZF family (Rathjen 2005, **cited**) but with Replacement in place of Collection and no Union. I recommend the plain name "T₀" in the book, described by its axiom list.

### 2.4 Intermediate tiers

The natural lattice is T₀ ⊂ T₁ᵃ, T₁ᵇ ⊂ T₂. Both intermediate tiers are natural statements:

- T₁ᵃ (`isEssSmall Ω₀`, "every set has a small type of members", equivalent to `V.Presentation.small` by the prior `SharpPresentation`/`PresentationNeedsResizing`) is ZF with Δ₀-Separation and Replacement over Δ₀-LEM logic; classically Mathias's "Z₀ + Replacement" territory. It is the tier in which the book's L is constructed.
- T₁ᵇ (`NR`) is T₀ + full Separation + internal LEM at ℓ+1, with no Union or Power. It is the "logic" half; it is what `Classical`, reflection and the Skolem-hull arguments spend.

The owner's sketch "T₁ = T₀ + Ω¬¬-resizing ⇒ Union + Power + Δ₀ tiers" is right except that the Δ₀ tier is already in T₀.

## 3. The L analysis

### 3.1 Where the construction of L spends resizing

From `L.Definability`, `L.Constructible`, `L.Stage` and the call-site survey of `Classical` (section 7), resizing is used at three kinds of place:

| Site | What is needed | Tier |
| --- | --- | --- |
| `DefOf.Def A = sett (Formula ⟪ A ⟫ 1) defSet`; `defSet φ = sett (Σ m : ⟪ A ⟫. smallSat φ m) …` | `⟪ A ⟫` as an index type; `smallSat` is `rsz` of a sheaf truth value over `SM`, but it is Δ₀-small anyway (`Delta0Small`/`MerePresentation`) | T₁ᵃ |
| `LsetStep α rec = ⋃ᶠ ⟪ α ⟫ (λ m → 𝒟ₒ (rec …))` | `⟪ α ⟫` as the union index | T₁ᵃ |
| `L.Stage.leastOrd`: `byCases Smaller`, `extract`; `L.Ordinal.Linear.ord-tri`: `byCases (⊆ᵇ-prop A B)`, `null→stable` on bounded witnesses; `L.Ordinal.SquareLaw.maxOrd` (`caseSheaf` on `_∈ₛ_`) | `extract` is free (`extract♯`); the decided propositions are bounded existentials/universals, Ω₀-small, so `byCases₀` suffices | T₁ᵃ after rewriting the call to the Ω₀ code; currently NR |
| `L.FormulaReflection` (`null→stable` on `(x ∷ γ) ⊨ χ`, unbounded χ), `L.Axioms.Full.hasSeparationL`, `L.GCH.SkolemHull` (`excluded-middle (a .fst)` for arbitrary `a : Ω♯`, `null→stable` on unbounded ∃), `L.WellOrder.Base.leastOf` (`byCases` on `Σ[ a ∶ A ] P a` for `P : A → Ω♯ ℓ`), `L.Choice.FiniteStageOrders` (`excluded-middle (Q i)`, `null→stable` on `Acc♯`), `L.CardinalAbove` (`small (Good R)`, `Encoding.code (PreTₚ x y)`), `L.Axioms.Power.Bound.rsz (isL v)` (`isL` is an unbounded existential) | genuine null resizing of (ℓ+1)-propositions with unbounded quantifiers | T₁ᵇ (NR) |

`Encoding.code` is used only in `V.Presentation`, `V.Constructions` and `L.CardinalAbove`; the first two are replaced by `Ω₀` codes in the prior `SharpPresentation`/`SharpConstructions`, the third codes a null relation, which NR covers. `Classical.extract` (14 modules) is `extract♯` and needs nothing. `V.CantorBernstein` already instantiates `Classical` at `sameLevel`: resizing-free in content; it takes `Ωr` only for `⟪_⟫`.

### 3.2 The strongest resizing-free statement about L

The book's `Lset : S → S` cannot be made resizing-free: an index type for `𝒟 A` and for the stage union must be a *function of the set*, and `PresentationNeedsResizing` shows that already `Mem {∅, {∅}} ≃ Ω₀`. Mere presentations suffice only for null goals, and "a set with an index type" is not a proposition. So the T₀ L must carry index types in its construction. Probe `TreeL` (machine-checked, no parameter) builds:

- `V₀`, the W-type `sup : (X : Type ℓ) → (X → V₀) → V₀`, with `idx`, `br` and `⌊_⌋ : V₀ → V♯`;
- `Ω₀`-valued satisfaction `_⊨₀_` for `Formula (idx t) n` over the index type of a tree, with atomic relations `∈₀` (`∈-small`) and `_~_` (`LocallySmall`), connectives `∧₀`, `∨₀ = ¬¬(⊎)`, `⇒₀`, `∀₀`, `∃₀ = ¬¬Σ`;
- `defSet₀`, `𝒟₀ : V₀ → V₀` (index `Formula (idx t) 1`), `⋃₀` of a small family;
- `L₀ : I → V₀` along any `(I , <)` with `WellFounded _<_`, by `WFI.induction`, with its computation law `L₀-compute`;
- `isL₀ x = ∥ Σ (N : Notation) (i : I N). x ∈ᵗ ⌊ L₀ i ⌋ ∥♯`, a null class at level ℓ+1 like the book's `isL`;
- `Abs.abs`: for a tree `t` whose branches are transitive (members of a branch are merely indexed), every Δ₀ formula has the same truth value under `_⊨₀_` (indices) and under the book's sheaf semantics on `V♯` (constants mapped by `el`, environments by `map el`), as an equivalence of propositions. This is the lemma behind Δ₀-Separation for `L₀` and plays the role of `FOL.Absoluteness.Single.abs₀`.

**Claim (argued, not machine-checked):** with these pieces, `𝒮ᵥ ↾ isL₀ ⊨ T₀ + Union + Δ₀-Replacement`, a KP-like fragment with Infinity and full ∈-Induction (intuitionistic, Δ₀-LEM). The remaining work is the stage bookkeeping the book already does for `Lset` (directedness of stages via ordinal-notation sums, monotonicity, "every element of a stage is definable at the next stage"), transported from `L.Axioms.Basic` to notations. Union holds in L₀ because every element of a stage is a `defSet₀`, hence comes with an index type, and the union of an indexed family is `⋃₀`. Power Set, full Separation and Choice remain T₂: Power Set bounds the stages of *all* constructible subsets, which needs `𝒫V` (T₁ᵃ) and a small code of `isL` (NR); Separation needs reflection (NR); Choice needs the whole well-ordering development.

### 3.3 How `L ⊨ ZFC` and `L ⊨ GCH` lift

1. **Agreement under T₁ᵃ (the lifting theorem for L).** For a V♯-ordinal `α` with real presentation `⟪ α ⟫`, take the notation `I = ⟪ α ⟫`, `m < n = ⟪α⟫↪ m ∈₀ ⟪α⟫↪ n`, well-founded by `foundationV` and nullness. **Claim (argued):** by well-founded induction on `m`, `⌊ L₀ m ⌋ ≡ Lset (⟪α⟫↪ m)`, using `⌊ 𝒟₀ t ⌋ ≡ 𝒟 ⌊ t ⌋` for transitive trees (which is `abs` plus extensionality) and that `⟪_⟫≃` identifies the union over `{ j : j < m }` with the union over `⟪ ⟪α⟫↪ m ⟫`. Hence `isL₀ ≡ isL` as classes and `𝒮ᵥ ↾ isL₀ ≡ 𝒮ʟ`. This transports the T₀ result onto the book's structure.
2. **The rest is the existing development** under `ΩResizing♯`: `L⊨ZF`, `L⊨ZFC`, `L⊨GCH` as now, with `Ωr` replaced by `Ω♯r` (section 5). Origin keeps its statements, with the assumption weakened to `ΩResizing♯` or, to keep Origin literally unchanged, through the one-line adapter `Ωr→Ω♯r`.

"Every V♯-ordinal is merely tree-presented" is *not* needed with notations; it would be needed if `L₀` were indexed by `V₀`-ordinals, and I believe it fails without a choice principle (it would require `∥_∥♯` to commute with `Π` over `⟪ α ⟫`). That is why `TreeL` indexes stages by well-founded relations.

## 4. Formal statement design

### 4.1 Records (machine-checked, `ZF0Model.agda`)

```agda
module ZF0Model {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ ℓ)) where

↑₀ : Ω₀ → Ω♯ ℓ                                  -- Lift of a small null proposition

record isZF₀Model : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    extensional     : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b
    foundation      : Sheafified.WellFounded♯ _∈ᵗ_ ℓ
    hasEmpty        : isContr (SetOf (λ _ → ⊥̃))
    hasPair         : (a b : S) → isContr (SetOf (λ x → (x ≈ˢ a) ∨̃ (x ≈ˢ b)))
    hasSeparation₀  : (a : S) (Q : S → Ω₀) → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ↑₀ (Q x)))
    hasSeparationΔ₀ : (a : S) (φ : Formula S 1) → Δ₀ φ
                    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))
    hasReplacement  : …                          -- verbatim the isZFModel field
    numeral numeral-zero numeral-suc hasInfinity -- verbatim the isZFModel fields

record ZFLift (zf₀ : isZF₀Model) : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    hasUnion      : (a : S) → isContr (SetOf (λ x → ∃̃[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y)))
    hasSeparation : (a : S) (φ : Formula S 1) → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))
    hasPower      : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))

assemble : (zf₀ : isZF₀Model) → ZFLift zf₀ → isZFModel   -- record algebra, no proof
```

`isZFModel` and `isZFCModel` are untouched. A record family indexed by available axioms is not worth its cost: exactly three fields are missing and `ZFLift` names them. If the intermediate tiers are to be book statements, add `ZFLift₁` with `hasUnion` and `hasPower` (as in `V1Lift`).

### 4.2 Theorems (machine-checked, `V0Model`, `V1Lift`, `NRSeparation`)

```agda
V⊨ZF₀        : isZF₀Model 𝒮ᵥ                                           -- no parameter
T₁.lift₁     : (Ω₀r : isEssSmall Ω₀) → ZFLift₁                          -- Union, Power
separationNR : NR → (a : S) (φ : Formula S 1) → isContr (SetOf …)       -- no Ω₀r
liftV        : ΩResizing♯ → ZFLift V⊨ZF₀
V⊨ZF♯        : ΩResizing♯ → isZFModel ;  V⊨ZF♯ r = assemble V⊨ZF₀ (liftV r)
V⊨ZF         : ΩResizing (ℓ-suc ℓ) ℓ → isZFModel ;  V⊨ZF Ωr = V⊨ZF♯ (Ωr→Ω♯r Ωr)
```

The lift is specific to the structure: a generic `lift : ΩResizing♯ → isZF₀Model 𝒮 → isZFModel 𝒮` for arbitrary `𝒮` is false in spirit (nothing in `isZF₀Model` says the structure's sets have presentations), so the generic part is `assemble` and the structure-specific part is `ZFLift`. For L:

```agda
L₀⊨T₀    : isZF₀Model (𝒮ᵥ ↾ isL₀) × hasUnion … × hasReplacementΔ₀ …   -- new, resizing-free
isL₀≡isL : (Ω₀r : isEssSmall Ω₀) → isL₀ ≡ isL                        -- lifting theorem (T₁ᵃ)
L⊨ZFC    : ΩResizing♯ ℓ → isZFCModel ;  L⊨GCH : ΩResizing♯ ℓ → GCHStatement L⊨ZF
```

### 4.3 The assumption migration

`ΩResizing♯ ℓ = Σ[ Ω ∶ Type ℓ ] (Ω♯ ℓ ≃ Ω)` should become a record (`Ω`, `e`) in `Base.Impredicativity`, with `Ωr→Ω♯r`, `Ω♯r→NR`, `Ω♯r→essSmallΩ₀`, `NR×essSmall→Ω♯r` moved from the probes. `Classical` should be re-parameterized by `NR` (its only consumer is `null→stable`; `extract` becomes `extract♯`), and the free same-level toolkit (`byCases₀`, `excluded-middle₀`, `null→stable₀`, `extract♯`, `presented`, `Δ₀-small`) should join `Base.InternalClassical`/a new `Base` module with no parameter.

## 5. Module table and plan

101 modules take `Ωr` (94 in `L`, 6 in `V`, plus the two parameterized sections of `Base.InternalClassical`).

| Group | Modules | (a) substantive use and tier | (b) pass-through | (c) after restructuring |
| --- | --- | --- | --- | --- |
| Base | `Base.InternalClassical` | `Classical.null→stable`, `¬¬→∥∥♯`, `excluded-middle`, `byCases` (NR); `extract` (free); `Encoding` (Ω₀r) | none | parameter-free same-level section; `Classical (nr : NR)`; drop `Encoding` for Ω₀ codes |
| V presentation | `V.Presentation` | `small`, `settSmall`, `_∈ₛ_` (Ω₀r); `extract⟪⟫` free | none | `(Ω₀r : isEssSmall Ω₀)` only, as `SharpPresentation` |
| V constructions | `V.Constructions` | `⋃`, `sucV`, `ω`, `𝒫V` (Ω₀r); `separate` (NR) | none | `(Ω₀r)`; `separate` becomes the T₀ `Separation0` form with an Ω₀ code supplied by NR |
| V model | `V.Model` | assembles | passes `Ωr` on | `assemble V⊨ZF₀ ∘ liftV`; T₀ part parameter-free |
| V other | `V.Coding`, `V.Collapse`, `V.CantorBernstein` | `⟪_⟫` only; CantorBernstein's `Classical` is at `sameLevel` (free) | yes | `(Ω₀r)` |
| L core | `L.Definability`, `L.Constructible`, `L.Ordinal`, `L.Ordinal.Stages`, `L.Rank`, `L.Mostowski`, `L.Absoluteness`, `L.Axioms.Basic/Numerals/Infinity/Separation` | `⟪_⟫`, `⋃ᶠ`, `rsz` of Δ₀ satisfaction (`⊨ᵐ-small`, replaceable by `Δ₀-small`); no `Classical` | mostly | `(Ω₀r)` |
| L stages/order | `L.Stage`, `L.Ordinal.Linear`, `L.Ordinal.SquareLaw`, `L.Choice.FirstIntersectionStage`, `L.Recursion`, `L.Recursion.Graph` | `extract` (free); `byCases`/`null→stable` on *bounded* propositions | none | `(Ω₀r)` after rewriting about 10 call sites to `byCases₀` on Ω₀ codes |
| L reflection/separation | `L.ExistentialReflection`, `L.FormulaReflection`, `L.Axioms.Full`, `L.Axioms.Power`, `L.WellOrder.Base`, `L.Hierarchy`, `L.Model` | `null→stable`/`byCases` on unbounded formula truth, `rsz (isL v)`, `leastOf` over `P : A → Ω♯ ℓ` | none | `(Ω₀r) (nr : NR)`; `WellOrder.Base.leastOf` can be split into an Ω₀-valued version (free) and the general one (NR) |
| L coding (31) | `L.Coding.*` | `Classical.extract` only (`EnvironmentSet`, `Injection`): free; the `code` identifiers are formula codes, not resizing | yes, but they import `Axioms.Full`/`Hierarchy`, so transitively NR | `(Ω₀r nr)` by transitivity; no content change |
| L choice (12) | `L.Choice.*` | `FiniteStageOrders`: `excluded-middle (Q i)` on (ℓ+1)-props, `null→stable` on `Acc♯` (NR); others pass through | mostly | `(Ω₀r nr)` |
| L GCH (24) | `L.GCH.*`, `L.CardinalAbove`, `L.Cardinal`, `L.CantorBernstein`, `L.InjectionComposition`, `L.DefinableInjection` | `SkolemHull`: `excluded-middle (a .fst)` on arbitrary `Ω♯` values, `null→stable` on unbounded ∃ (NR); `CardinalAbove`: `small (Good R)`, `Encoding` on `PreTₚ` (NR); `HullCounting`, `CardinalSquareLaw`, `ConstructibleHull`, `OrderType`, `BelowSuccessorCardinal`: `byCases` on membership/equality/bounded ∃ (Ω₀r) and `extract` (free) | mostly | `(Ω₀r nr)`; some `byCases` could become `byCases₀`, with no reason to |

**Plan**, in order:

1. `Base.Impredicativity`: `ΩResizing♯` record and the four conversion lemmas (from `SharpResizing`), ~80 lines. `Base.InternalClassical`: same-level toolkit (from `SameLevel`, `Extract`, `MerePresentation`), `Classical` over `NR`, ~150 lines changed.
2. `V.Presentation`, `V.Constructions`: adopt the `SharpPresentation`/`SharpConstructions` bodies with parameter `(Ω₀r : isEssSmall Ω₀)`; `V.Model`: T₀ module from `V0Model`/`MerePresentation` (~300 lines) plus `assemble`/`liftV`. `V.Coding`, `V.Collapse`, `V.CantorBernstein`: header change only.
3. `L.*` headers: mechanical replacement `(Ωr : ΩResizing (ℓ-suc ℓ) ℓ)` → `(Ω♯r : ΩResizing♯ ℓ)` and `{ℓ} Ωr` → `{ℓ} Ω♯r` (94 headers, ~1,500 import lines, sed-able); `open Classical (ΩResizing→Resizing Ωr)` → `open Classical (Ω♯r→NR Ω♯r)` (22 modules), `rsz` sites (4 modules). The finer Ω₀r/NR split is an optional second pass, bottom-up.
4. T₀-L: new modules (`L.Predicative.{Trees,Satisfaction,Stages,Axioms}`) from `TreeL`, ~2,000–4,000 lines; the lifting theorem `isL₀≡isL`, ~300 lines. This is the only genuinely new mathematics and should be scheduled separately.
5. Origin: statements unchanged; `V⊨ZF`, `L⊨ZFC`, `L⊨GCH` take `ΩResizing♯` or keep `ΩResizing (ℓ-suc ℓ) ℓ` through `Ωr→Ω♯r`.

**Risks.**

- *Performance of the parameter change.* Handbook M-19: an axiom parameter costs nothing; both shapes are abstract Σ-types. The danger is *computed* module arguments: applying an Ω₀r-module from an Ω♯r-module as `L.X {ℓ} (Ω♯r→essSmallΩ₀ Ω♯r)` puts a non-variable term into every copied stored type (A-4, A-5). Mitigation: one uniform parameter in L, derive `Ω₀r`/`nr` inside `Base` as opaque projections, never apply a heavy module at a computed argument. The `aec30f8a` incident (`dev/resizing/baseline/README.md`, 1.1 s → 240 s) concerns sealed helpers reached through a module application, not the parameter; the migration must not move any `opaque` block across module boundaries, and each step must be gated by `make typecheck-cold` against a same-day control (Q-14).
- *A new conversion hazard, measured in this study.* In `TreeL.Abs.abs`, the existential witness written with projections `w .fst`, `w .snd .fst` inside `∈-small (el (w .fst)) v'` did not finish in 300 s at the 8 GB cap; the identical term with the witness destructured by a pattern lambda (`wit (m , p , q)`) checks in 0.96 s (bisect logs `TreeL-G1`, `TreeL-L`, `TreeL-K`). This is a handbook-grade rule (near C-11/C-27): destructure Σ-witnesses by pattern before feeding them to an `elimProp`-defined code such as `∈-small`. The same pattern (`∈-small (el m)`) appears in every future Ω₀-coded L proof.
- *`Classical` call sites.* `extract` (14 modules) is a drop-in `extract♯`; `byCases`/`null→stable` on bounded propositions need an Ω₀ code each only if the Ω₀r/NR split is pursued.
- *Concurrent edits.* `FOL.ZFStructure` and `FOL.Absoluteness` differ in the worktree from the scratch copy the probes used (`logs/code-compare.txt`, 25 of 27 Base/FOL/V modules identical); the design does not depend on those edits.
- *Literary cost.* All 101 chapters explain `Ωr` in three languages; the migration is prose-visible everywhere, the largest cost item, outside this study.

## 6. Forcing and geology

Assessments, not probes, for `research/forcing/active` and `hyperdoctrine-forcing-study.md`:

- **Resizing-free (T₀).** Names and conditions as presented sets; the truth lemma for Δ₀ formulas, because its Boolean values are suprema over *presented* families of conditions and Δ₀ truth is Ω₀-valued (`MerePresentation.Δ₀-small` is the model-side ingredient); the generic extension as a class of names with its Δ₀ fragment; transfer of the ground's T₀ axioms (∅, Pair, Infinity, Replacement by the same `elimProp` argument).
- **T₁ᵃ.** The name hierarchy over a set of conditions and its union/power constructions (K6 Power Set transfer uses the ground's power set of names, i.e. `𝒫V`); mixing of names along antichains (a function out of the members of a set).
- **T₁ᵇ / T₂.** Boolean values of unbounded formulas (the study's section 1: they exist only through ground Separation, hence NR); full Separation and Replacement in the extension; ground definability (Laver–Woodin) and all of geology: the mantle is an intersection over all grounds, a class given by an unbounded formula whose truth value sits at ℓ+1, so even its *statement* as an Ω₀-class needs NR. Geology's content is ZFC-level and should be stated as T₂ theorems with a T₀ *syntactic* layer (names, conditions, Δ₀ truth lemma) factored out.

## 7. Probes

Directory `dev/resizing/tiered-design/`. Compiler `_build/outcrop-agda/bin/outcrop-agda` (Agda 2.8.0, cubical 0.9), flags `--no-libraries --safe --cubical --guardedness --no-import-sorts -WnoUnsupportedIndexedMatch`, `GHCRTS="-A64m -I0 -M8g"`, `timeout 900` (`timeout 300` for the bisect runs), wrapper `check.sh` (adds `-i ../predicative-probe -i ../internal-resizing`). Book sources are read from the scratch copy of the pure-check tree used by the prior probes; `logs/code-compare.txt` records that its Agda code equals the worktree `src/` for all Base/FOL/V modules except `FOL/Absoluteness` and `FOL/ZFStructure` (edited concurrently by another agent; the probes use their committed code). At most one Agda process from this study at a time; another agent's process was running during most runs (two machine-wide). Interfaces went to the ignored `_build/2.8.0/agda/dev/resizing/tiered-design/` (removed after the final run) and next to the scratch sources. No git state was changed.

Final sequential run (`logs/summary.txt`, 2026-10-08 15:07, worktree HEAD `e78d6066`):

| File | Content | Exit | Time |
| --- | --- | --- | --- |
| `ZF0Model.agda` | `isZF₀Model`, `ZFLift`, `assemble` for any sheaf `ZFStructure` | 0 | 1 s |
| `V0Model.agda` | `V⊨ZF₀ : isZF₀Model 𝒮ᵥ`, no parameter: Fin-numerals, `nullSetOf`, Replacement by `elimProp` | 0 | 1 s |
| `MerePresentation.agda` | `presented`, `nullSmall`, `Δ₀-small` with no assumption, `separationΔ₀` | 0 | 1 s |
| `Delta0Small.agda` | `Δ₀-small` and `separationΔ₀` through real presentations (parameter `isEssSmall Ω₀`), the version the prior report argued | 0 | 1 s |
| `NRSeparation.agda` | `NR → Separation for every formula`, no presentations | 0 | 0 s |
| `V1Lift.agda` | `ZFLift₁`, `liftV : ΩResizing♯ → ZFLift V⊨ZF₀`, `V⊨ZF♯ = assemble V⊨ZF₀ ∘ liftV`, `V⊨ZF` from `ΩResizing (ℓ-suc ℓ) ℓ` | 0 | 1 s |
| `TreeL.agda` | `V₀`, `⌊_⌋`, `_⊨₀_`, `defSet₀`, `𝒟₀`, `⋃₀`, `Stages.L₀` + `L₀-compute`, `Notation`, `isL₀`, `Abs.abs` (Δ₀ absoluteness) | 0 | 1 s |

Bisect record for `TreeL` (all `timeout 300`): full file with projected witness, exit 124 at 8.6–8.7 GB RSS (`TreeL-bisectA/B/D`, `TreeL-E/F2/G2/G3/H/J`); existential clause holed, 0.98 s (`bisectC`); witness-function membership component holed, 0.96 s (`G1`); `invEq` argument holed, 0.91 s (`L`); pattern-lambda witness, exit 0 in 0.96 s (`K`, now `TreeL.agda`).

Commands, from the probe directory:

```sh
pgrep -x agda | wc -l                      # wait while it shows 2
for f in ZF0Model V0Model MerePresentation Delta0Small NRSeparation V1Lift TreeL; do
  ./check.sh $f.agda > logs/$f.log 2>&1; echo "$f exit=$?"
done
```

Identifier survey for the module table (Agda code lines only, worktree `src/`): 101 modules take `Ωr`; `rsz` in 4 (`V.Presentation`, `V.Constructions`, `L.Definability`, `L.Axioms.Power`); `module Classical` opened in 22; `Encoding` in 4; `extract` in 14; `byCases` in 11; `null→stable`/`excluded-middle` in 5 (one of them, `V.CantorBernstein`, at `sameLevel`). Regenerate with a loop over `grep -rl "Ωr" src` counting those identifiers in fenced code.

## 8. References

- Barwise, J. (1975). *Admissible Sets and Structures*. Springer. (KP, L_α for admissible α.)
- de Jong, T., Escardó, M. H. (2023). On small types in univalent foundations. LMCS 19(2). (Ω¬¬-Resizing, Definition 2.4; Prop. 2.7.)
- Friedman, H. (1973). The consistency of classical set theory relative to a set theory with intuitionistic logic. JSL 38.
- Jäger, G. (1986). *Theories for Admissible Sets*. Bibliopolis. (KP and the constructible hierarchy along notations.)
- Mathias, A. R. D. (2001). The strength of Mac Lane set theory. APAL 110. (Z₀, MAC, Δ₀-Separation systems.)
- Rathjen, M. (2005). The constructive Hilbert program and the limits of Martin-Löf type theory. Synthese 147. (Strength of IKP, CZF and type theories.)
- Rathjen, M. (2012). Constructive Zermelo–Fraenkel set theory, power set, and the calculus of constructions. (CZF + Pow ≡ KP(𝒫).)
- Rijke, E., Shulman, M., Spitters, B. (2020). Modalities in homotopy type theory. LMCS 16(1). (Nullification; Example 2.28 on resizing.)
- Univalent Foundations Program (2013). *Homotopy Type Theory*, §10.5. (The plain cumulative hierarchy as a model of CZF; the W-type behind `V₀`.)
- `dev/resizing/predicative-probe/REPORT.md`, `dev/resizing/internal-resizing/REPORT.md` and their probes.
- `dev/cubical-agda-performance.md`: rules A-4, A-5, C-11, C-27, M-19, P-1, Q-14, S-13.
- `dev/resizing/baseline/README.md`: the `aec30f8a` regression record.

