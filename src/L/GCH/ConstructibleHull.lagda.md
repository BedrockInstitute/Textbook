```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Locating the hull and its collapse inside L
<!--zh-->
# 在 L 中定位 Skolem 壳及其塌缩
<!--ja-->
# 包とその崩壊を L の内部に置く
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing; ΩResizing→Resizing )
```

<!--en-->
This chapter shows that the Skolem hull of a constructible set and every value of its collapse belong to the constructible universe, by coding the collapse and presenting the hull as an iteration through the natural numbers (`hullL`{.Agda}). With this, condensation applies to hulls of constructible sets (`condenses′`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明可构造集合的 Skolem 壳及其塌缩的每个值都属于可构造宇宙：办法是编码塌缩，并把壳表示为经自然数的迭代 (`hullL`{.Agda})。据此，凝聚适用于可构造集合的壳 (`condenses′`{.Agda})。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、構成可能集合の Skolem 包と、その崩壊の各値が構成可能宇宙に属することを証明する。崩壊を符号化し、包を自然数にわたる反復として表す (`hullL`{.Agda})。これにより、構成可能集合の包に対して凝縮が適用できる (`condenses′`{.Agda})。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.GCH.ConstructibleHull {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; Ω♯; ⟨_⟩♯; hProp♯≡; isSheaf; ∥_∥♯[_]; ∥_∥♯ₚ[_]; isNull∥∥♯; ∣_∣♯; rec♯; map♯
        ; bind♯; module Connectives; absurd♯; isSheafΣnull )
open import Base.InternalClassical using ( module Classical )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Formula; var; con; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ¬̇_; ∃̇_; ∀̇_; ∀̇∈; ⊥̇ )
open import FOL.Manipulation.ConstantMapping using ( mapFo; mapFo-comp )
open import FOL.Manipulation.Relabelling using ( ⊨-map )
open import FOL.Manipulation.Renaming using ( renameFo; module Sat )
import FOL.Absoluteness
import FOL.Semantics
open import V.Hierarchy {ℓ}
  using ( V♯; _∈_; sep; trunc; 𝒮ᵥ; isSheafV♯; ∈-induction; extensionalV; nullPath )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber; ∈∈ₛ )
open import V.Coding {ℓ} Ωr using ( pr; module VCode )
open import V.Constructions {ℓ} Ωr using ( ∅; ⁅_⁆s; ⁅_,_⁆; sucV; #_; ω; pair← )
open import V.Collapse {ℓ} Ωr using ( module Collapse )
open import L.Constructible {ℓ} Ωr
  using ( 𝒮ʟ; isL; nullIsL; isL-trans; IsOrd; Lset; Lset-out; Lset→isL; Lset-trans; 𝒟ₒ; 𝒟ₒ∋⊆; L≡ )
open import L.Ordinal {ℓ} Ωr using ( mem-ord; #∈ω )
open import L.Ordinal.Stages {ℓ} Ωr using ( isL-ord )
open import L.Axioms.Basic {ℓ} Ωr using ( LsetS; ∅ʟ; extensionalL )
open import L.Axioms.Full {ℓ} Ωr using ( hasSeparationL )
open import L.Axioms.Infinity {ℓ} Ωr using ( ωʟ; ω-specL )
open import L.Axioms.Numerals {ℓ} Ωr using ( numeralL-fst )
open import L.Recursion {ℓ} Ωr using ( Recursion; module Of; mereFunct )
open import L.Recursion.Graph {ℓ} Ωr using () renaming ( module Graph to RecursionGraph )
open import L.Definability {ℓ} Ωr using ( module DefOf )
open import L.Coding.Model {ℓ} Ωr using ( prAtL; prAtL-adequate; envOverAt; envOverAt-transport )
open import L.Coding.Expressions {ℓ} Ωr using ( numL; sucAtL; sucAtL-adequate; consAtL; consAtL-adequate )
open import L.Coding.Environment {ℓ} Ωr using ( env; cons )
open import L.Coding.EnvironmentSet {ℓ} Ωr using ( envS; Ix; envOver; module Recover )
open import L.Coding.SatisfactionBridge {ℓ} Ωr using ( graph; envFor; envFor-graph )
open import L.Coding.CodeSet {ℓ} Ωr using ( AllCodes; keyS; key∈AllCodes )
open import L.Coding.CodeConstructibility {ℓ} Ωr using ( cupʟ; cupʟ-inl; cupʟ-inr )
open import L.Coding.UniformSatisfaction {ℓ} Ωr using ( val-sat )
open import L.Choice.CanonicalNames {ℓ} Ωr using ( limitCode; numeral∈limit; pr∈limit )
open import L.Choice.NameComparison {ℓ} Ωr using ( freeCode-in; freeCode-out )
open import L.Choice.InternalWellOrder {ℓ} Ωr using ( relL; relL-fill; relL-rep )
open import L.Choice.StageOrders {ℓ} Ωr using ( orderAt; relOf )
open import L.WellOrder.Base {ℓ} using ( SWO♯; module SWO♯; IsLeast; isPropLeastOf )
  renaming ( Tri to Tri∙; lt to tri-lt; eq to tri-eq; gt to tri-gt )
open import L.GCH.CardinalSquareLaw {ℓ} Ωr using ( module Relation )
open import L.GCH.OrderType {ℓ} Ωr
  using ( Holds; Complete; Src; ValueIs; Correct; completeAt; complete-in; complete-out; valueAt
        ; value-in; value-out; correctAt; correct-in; correct-out )
open import L.GCH.OmegaRecursion {ℓ} Ωr using ( module Iterate )
open import L.GCH.SkolemHull {ℓ} Ωr using ( module HullStage; module Frame )
open import L.InjectionComposition {ℓ} Ωr using ( appC; appC-adequate )
open import L.GCH.AdequateStages {ℓ} Ωr using ( Superadequate )
open import L.Coding.SatisfactionGraphSet {ℓ} Ωr using ( module SatGraph )
open import L.GCH.CondensationTransfer {ℓ} Ωr using ( module Condense )
```

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
open Classical (ΩResizing→Resizing Ωr) using ( byCases )
```

```agda
open import Cubical.Foundations.Prelude using ( J )
open import Cubical.Foundations.HLevels using ( isPropΠ2; isSetΣ )
open import Cubical.Data.Nat.Properties using ( max )
open import Cubical.Data.Nat.Order using ( _≤_; left-≤-max; right-≤-max )
```

```agda
module CS = ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans using ( _⊨ᵐ_ )
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
module Ren = Sat 𝒮ʟ id using ( Agrees; ⊨-rename )
module SemV = FOL.Semantics 𝒮ᵥ (sheafTruth V♯) using ( module At )
```

```agda
private
  i0 : ∀ {k} → Fin (suc k)
  i0 = zero
  i1 : ∀ {k} → Fin (suc (suc k))
  i1 = suc i0
  i2 : ∀ {k} → Fin (suc (suc (suc k)))
  i2 = suc i1
  i3 : ∀ {k} → Fin (suc (suc (suc (suc k))))
  i3 = suc i2
  i4 : ∀ {k} → Fin (suc (suc (suc (suc (suc k)))))
  i4 = suc i3
  i5 : ∀ {k} → Fin (suc (suc (suc (suc (suc (suc k))))))
  i5 = suc i4
  i6 : ∀ {k} → Fin (suc (suc (suc (suc (suc (suc (suc k)))))))
  i6 = suc i5

  nullΣ : {A : hProp (ℓ-suc ℓ)} {B : ⟨ A ⟩ → hProp (ℓ-suc ℓ)}
        → isNull ℓ A → ((a : ⟨ A ⟩) → isNull ℓ (B a))
        → isNull ℓ ((Σ[ a ∶ ⟨ A ⟩ ] ⟨ B a ⟩) , isPropΣ (A .snd) (λ a → B a .snd))
  nullΣ {A} {B} nA nB P d f = a , nB a P d (λ p → subst (λ x → ⟨ B x ⟩) (A .snd (f p .fst) a) (f p .snd))
    where
    a : ⟨ A ⟩
    a = nA P d (λ p → f p .fst)

  ρs : Fin 2 → Fin 2
  ρs zero = suc zero
  ρs (suc zero) = zero

  ρf : Fin 2 → Fin 3
  ρf zero = zero
  ρf (suc zero) = suc (suc zero)

  ags : (Z'' w : CS.S) → Ren.Agrees ρs (Z'' ∷ w ∷ []) (w ∷ Z'' ∷ [])
  ags Z'' w zero = refl
  ags Z'' w (suc zero) = refl

  agf : (w Z' Z : CS.S) → Ren.Agrees ρf (w ∷ Z' ∷ Z ∷ []) (w ∷ Z ∷ [])
  agf w Z' Z zero = refl
  agf w Z' Z (suc zero) = refl
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module PiIn (Mʟ : CS.S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  M : S
  M = Mʟ .fst

  module C = Collapse M using ( Fiber; π; π-compute; πX; πX-member; π∈-fwd )

  memL : (y : S) → y ∈ᵗ M → ⟨ isL y ⟩
  memL y y∈M = isL-trans {x = M} {y = y} y∈M (Mʟ .snd)

  up : (y : S) → y ∈ᵗ M → CS.S
  up y y∈M = y , memL y y∈M

  π-mem-out : (x w : S) → w ∈ᵗ C.π x
            → ∥ Σ[ y ∶ S ] ((y ∈ᵗ x) × (y ∈ᵗ M) × (C.π y ≡ w)) ∥♯[ ℓ ]
  π-mem-out x w w∈ = map♯ mk (subst (λ u → w ∈ᵗ u) (C.π-compute x) w∈)
    where
    mk : Σ[ p ∶ C.Fiber x ] (C.π (⟪ x ⟫↪ (p .fst)) ≡ w)
       → Σ[ y ∶ S ] ((y ∈ᵗ x) × (y ∈ᵗ M) × (C.π y ≡ w))
    mk (p , q) = ⟪ x ⟫↪ (p .fst)
               , ( member x (p .fst)
                 , ∈∈ₛ {a = ⟪ x ⟫↪ (p .fst)} {b = M} .snd (p .snd)
                 , q )

  private module Membership = Relation Mʟ Mʟ
            ((var i1 ∈̇ con Mʟ) ∧̇ ((var i0 ∈̇ con Mʟ) ∧̇ (var i1 ∈̇ var i0)))
            (λ y x → (y .fst ∈ M) ∧̃ ((x .fst ∈ M) ∧̃ (y .fst ∈ x .fst)))
            (λ y x z h → h) (λ y x z h → h)

  R : CS.S
  R = Membership.rel

  R-in : (y x : CS.S) → y .fst ∈ᵗ M → x .fst ∈ᵗ M → y .fst ∈ᵗ x .fst
       → Holds R y x
  R-in y x my mx yx = Membership.into y x my mx (my , mx , yx)

  R-out : (y x : CS.S) → Holds R y x
        → (y .fst ∈ᵗ M) × (x .fst ∈ᵗ M) × (y .fst ∈ᵗ x .fst)
  R-out = Membership.pair-out
```

```agda
  opaque
    piFo : Formula CS.S 2
    piFo = ∃̇ ( correctAt i0 R
             ∧̇ ( completeAt i0 R i2 ∧̇ valueAt i0 R i2 i1 ) )

    piFo-out : (v p : CS.S) → ⟨ (v ∷ p ∷ []) ⊨ piFo ⟩♯
             → ∥ Σ[ F ∶ CS.S ] (Correct F R × (Complete F R p × ValueIs F R p v)) ∥♯[ ℓ ]
    piFo-out v p = map♯ (λ { (F , (hc , (hm , hv))) → F
      , ( correct-out i0 R (F ∷ v ∷ p ∷ []) hc
        , ( complete-out i0 R i2 (F ∷ v ∷ p ∷ []) hm
          , value-out i0 R i2 i1 (F ∷ v ∷ p ∷ []) hv ) ) })

    piFo-in : (v p F : CS.S) → Correct F R → Complete F R p → ValueIs F R p v
            → ⟨ (v ∷ p ∷ []) ⊨ piFo ⟩♯
    piFo-in v p F hc hm hv = ∣ F
      , ( correct-in i0 R (F ∷ v ∷ p ∷ []) hc
        , ( complete-in i0 R i2 (F ∷ v ∷ p ∷ []) hm
          , value-in i0 R i2 i1 (F ∷ v ∷ p ∷ []) hv ) ) ∣♯
```

```agda
  private
    Pv : CS.S → S → hProp (ℓ-suc ℓ)
    Pv F x = ((xL : ⟨ isL x ⟩) → x ∈ᵗ M → (v : CS.S)
             → Complete F R (x , xL) → ValueIs F R (x , xL) v → v .fst ≡ C.π x)
           , isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ v → isPropΠ λ _ → isPropΠ λ _ → trunc (v .fst) (C.π x)

    nullPv : (F : CS.S) (x : S) → isNull ℓ (Pv F x)
    nullPv F x P d f xL xM v cmp val = sep P d (v .fst) (C.π x) (λ p → f p xL xM v cmp val)

  value-val′ : (F : CS.S) → Correct F R → (x : S) → ⟨ Pv F x ⟩
  value-val′ F hc = ∈-induction (Pv F) (nullPv F) go
    where
    go : (x : S) → ((y : S) → y ∈ᵗ x → ⟨ Pv F y ⟩) → ⟨ Pv F x ⟩
    go x IH xL x∈M v cmp val =
      extensionalV {a = v .fst} {b = C.π x} (λ w → hProp♯≡ (fwd w) (bwd w))
      where
      xS : CS.S
      xS = x , xL

      fwd : (w : S) → w ∈ᵗ v .fst → w ∈ᵗ C.π x
      fwd w w∈ = rec♯ ((w ∈ C.π x) .fst) ((w ∈ C.π x) .snd) read (val wS .fst w∈)
        where
        wS : CS.S
        wS = w , isL-trans {x = v .fst} {y = w} w∈ (v .snd)

        read : Σ[ y ∶ CS.S ] (Holds R y xS × Holds F y wS) → w ∈ᵗ C.π x
        read (y , (ry , fy)) =
          subst (λ t → t ∈ᵗ C.π x) e (C.π∈-fwd x (y .fst) y∈x y∈M)
          where
          y∈M : y .fst ∈ᵗ M
          y∈M = R-out y xS ry .fst
          y∈x : y .fst ∈ᵗ x
          y∈x = R-out y xS ry .snd .snd
          e : C.π (y .fst) ≡ w
          e = sym (IH (y .fst) y∈x (y .snd) y∈M wS (hc y wS fy .fst) (hc y wS fy .snd))

      bwd : (w : S) → w ∈ᵗ C.π x → w ∈ᵗ v .fst
      bwd w w∈ = rec♯ ((w ∈ v .fst) .fst) ((w ∈ v .fst) .snd) read (π-mem-out x w w∈)
        where
        read : Σ[ y ∶ S ] ((y ∈ᵗ x) × (y ∈ᵗ M) × (C.π y ≡ w)) → w ∈ᵗ v .fst
        read (y , (y∈x , y∈M , e)) = rec♯ ((w ∈ v .fst) .fst) ((w ∈ v .fst) .snd) inner (cmp yS ry)
          where
          yS : CS.S
          yS = up y y∈M
          ry : Holds R yS xS
          ry = R-in yS xS y∈M x∈M y∈x

          inner : Σ[ u ∶ CS.S ] Holds F yS u → w ∈ᵗ v .fst
          inner (u , fu) =
            subst (λ t → t ∈ᵗ v .fst) (eu ∙ e) (val u .snd ∣ yS , (ry , fu) ∣♯)
            where
            eu : u .fst ≡ C.π y
            eu = IH y y∈x (yS .snd) y∈M u (hc yS u fu .fst) (hc yS u fu .snd)
```

```agda
  value-val : (F : CS.S) → Correct F R → (x : CS.S) → x .fst ∈ᵗ M → (v : CS.S)
            → Complete F R x → ValueIs F R x v → v .fst ≡ C.π (x .fst)
  value-val F hc x = value-val′ F hc (x .fst) (x .snd)

  piFo-val : (q : CS.S) → q .fst ∈ᵗ M → (v : CS.S) → ⟨ (v ∷ q ∷ []) ⊨ piFo ⟩♯
           → v .fst ≡ C.π (q .fst)
  piFo-val q mq v h = rec♯ ((v .fst ≡ C.π (q .fst)) , trunc (v .fst) (C.π (q .fst)))
    (nullPath (v .fst) (C.π (q .fst)))
    (λ { (F , (hc , (hm , hv))) → value-val F hc q mq v hm hv })
    (piFo-out v q h)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Cut (K : CS.S) where
```
</summary>
<div class="submodule-fold-content">

```agda
    cutFo : Formula CS.S 1
    cutFo = var i0 ∈̇ con K

    opaque
      cut : CS.S
      cut = hasSeparationL Mʟ cutFo .fst .fst

      cut-mem : (y : CS.S) → (y CS.∈ˢ cut) ≡ ((y CS.∈ˢ Mʟ) ∧̃ ((y ∷ []) ⊨ cutFo))
      cut-mem = hasSeparationL Mʟ cutFo .fst .snd

      cut-in : (y : CS.S) → y .fst ∈ᵗ M → y .fst ∈ᵗ K .fst → y .fst ∈ᵗ cut .fst
      cut-in y my yK = subst ⟨_⟩♯ (sym (cut-mem y)) (my , yK)

      cut-out : (y : CS.S) → y .fst ∈ᵗ cut .fst → (y .fst ∈ᵗ M) × (y .fst ∈ᵗ K .fst)
      cut-out y h = subst ⟨_⟩♯ (cut-mem y) h
```

</div>
</details>

```agda
  Good : S → S → Type (ℓ-suc ℓ)
  Good δ q = q ∈ᵗ M → q ∈ᵗ Lset δ
           → Σ[ qL ∶ ⟨ isL (C.π q) ⟩ ] ((mq : q ∈ᵗ M)
                 → ⟨ ((C.π q , qL) ∷ up q mq ∷ []) ⊨ piFo ⟩♯)

  isPropGood : (δ q : S) → isProp (Good δ q)
  isPropGood δ q = isPropΠ2 λ _ _ → isPropΣ ((isL (C.π q)) .snd)
    λ qL → isPropΠ λ mq → (((C.π q , qL) ∷ up q mq ∷ []) ⊨ piFo) .fst .snd

  nullGood : (δ q : S) → isNull ℓ (Good δ q , isPropGood δ q)
  nullGood δ q P d f mq q∈ =
    nullΣ {A = isL (C.π q)}
      {B = λ qL → ((mq' : q ∈ᵗ M) → ⟨ ((C.π q , qL) ∷ up q mq' ∷ []) ⊨ piFo ⟩♯)
                , isPropΠ λ mq' → (((C.π q , qL) ∷ up q mq' ∷ []) ⊨ piFo) .fst .snd}
      (nullIsL (C.π q))
      (λ qL P' d' f' mq' → (((C.π q , qL) ∷ up q mq' ∷ []) ⊨ piFo) .snd P' d' (λ p → f' p mq'))
      P d (λ p → f p mq q∈)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Step (δ' : S) (oδ' : IsOrd δ')
              (IH : (q : S) → Good δ' q) where
```
</summary>
<div class="submodule-fold-content">

```agda
    module Sl = Cut (LsetS δ' oδ') using ( cut; cut-in; cut-out )

    Lδ'-trans : {x y : S} → y ∈ᵗ x → x ∈ᵗ Lset δ' → y ∈ᵗ Lset δ'
    Lδ'-trans {x} {y} = Lset-trans δ' {x = x} {y = y}

    πʟ : (y : CS.S) → y .fst ∈ᵗ Sl.cut .fst → CS.S
    πʟ y hy = C.π (y .fst) , IH (y .fst) (Sl.cut-out y hy .fst) (Sl.cut-out y hy .snd) .fst

    πʟ-graph : (y : CS.S) (hy : y .fst ∈ᵗ Sl.cut .fst)
             → ⟨ (πʟ y hy ∷ y ∷ []) ⊨ piFo ⟩♯
    πʟ-graph y hy =
      subst (λ y' → ⟨ (πʟ y hy ∷ y' ∷ []) ⊨ piFo ⟩♯) (L≡ refl)
        (IH (y .fst) my (Sl.cut-out y hy .snd) .snd my)
      where
      my : y .fst ∈ᵗ M
      my = Sl.cut-out y hy .fst

    private
      Rπ : Recursion
      Rπ = record
        { dom = Sl.cut ; graph = piFo
        ; funct = λ y hy → (πʟ y hy , πʟ-graph y hy)
          , λ { (v , h) → Σ≡Prop (λ w → ((w ∷ y ∷ []) ⊨ piFo) .fst .snd)
              (sym (L≡ (piFo-val y (Sl.cut-out y hy .fst) v h))) } }

    private module T = RecursionGraph Rπ using ( F; F-in; pair-out )

    Tab : CS.S
    Tab = T.F

    Tab-in : (y : CS.S) (hy : y .fst ∈ᵗ Sl.cut .fst) → Holds Tab y (πʟ y hy)
    Tab-in = T.F-in

    Tab-pair : (x v : CS.S) → Holds Tab x v
             → (x .fst ∈ᵗ Sl.cut .fst) × (v .fst ≡ C.π (x .fst))
    Tab-pair = T.pair-out
```

```agda
    Closed : CS.S → Type (ℓ-suc ℓ)
    Closed x = (y : S) (y∈x : y ∈ᵗ x .fst) (y∈M : y ∈ᵗ M)
             → y ∈ᵗ Sl.cut .fst

    slice-closed : (x : CS.S) → x .fst ∈ᵗ Sl.cut .fst → Closed x
    slice-closed x hx y y∈x y∈M =
      Sl.cut-in (up y y∈M) y∈M (Lδ'-trans {x = x .fst} {y = y} y∈x (Sl.cut-out x hx .snd))

    complete-of : (x : CS.S) → Closed x → Complete Tab R x
    complete-of x cl y ry = ∣ πʟ y' hy' , Tab-in y' hy' ∣♯
      where
      ro : (y .fst ∈ᵗ M) × (x .fst ∈ᵗ M) × (y .fst ∈ᵗ x .fst)
      ro = R-out y x ry
      y' : CS.S
      y' = up (y .fst) (ro .fst)
      hy' : y' .fst ∈ᵗ Sl.cut .fst
      hy' = cl (y .fst) (ro .snd .snd) (ro .fst)

    valueIs-of : (x : CS.S) → x .fst ∈ᵗ M → Closed x → (v : CS.S) → v .fst ≡ C.π (x .fst)
               → ValueIs Tab R x v
    valueIs-of x mx cl v ev w = fwd , bwd
      where
      fwd : w .fst ∈ᵗ v .fst → Src Tab R x w
      fwd w∈ = map♯ read (π-mem-out (x .fst) (w .fst) (subst (λ t → w .fst ∈ᵗ t) ev w∈))
        where
        read : Σ[ y ∶ S ] ((y ∈ᵗ x .fst) × (y ∈ᵗ M) × (C.π y ≡ w .fst))
             → Σ[ y ∶ CS.S ] (Holds R y x × Holds Tab y w)
        read (y , (y∈x , y∈M , e)) = up y y∈M
          , ( R-in (up y y∈M) x y∈M mx y∈x
            , subst (λ t → pr y t ∈ᵗ Tab .fst) e (Tab-in (up y y∈M) (cl y y∈x y∈M)) )

      bwd : Src Tab R x w → w .fst ∈ᵗ v .fst
      bwd = rec♯ ((w .fst ∈ v .fst) .fst) ((w .fst ∈ v .fst) .snd) (λ { (y , (ry , ty)) →
        subst2 (λ s t → s ∈ᵗ t) (sym (Tab-pair y w ty .snd)) (sym ev)
          (C.π∈-fwd (x .fst) (y .fst) (R-out y x ry .snd .snd) (R-out y x ry .fst)) })

    Tab-correct : Correct Tab R
    Tab-correct x v hxv = complete-of x cl , valueIs-of x mx cl v (Tab-pair x v hxv .snd)
      where
      hx : x .fst ∈ᵗ Sl.cut .fst
      hx = Tab-pair x v hxv .fst
      mx : x .fst ∈ᵗ M
      mx = Sl.cut-out x hx .fst
      cl : Closed x
      cl = slice-closed x hx
```

```agda
    module At (q : S) (mq : q ∈ᵗ M) (q⊆ : (y : S) → y ∈ᵗ q → y ∈ᵗ Lset δ') where
      qS : CS.S
      qS = up q mq

      cl : Closed qS
      cl y y∈q y∈M = Sl.cut-in (up y y∈M) y∈M (q⊆ y y∈q)

      module Mq = Cut qS using ( cut; cut-in; cut-out )

      private
        valR : Recursion
        valR = record
          { dom   = Mq.cut
          ; graph = piFo
          ; funct = λ y hy → mereFunct piFo y (wit y hy) }
          where
          wit : (y : CS.S) (hy : y .fst ∈ᵗ Mq.cut .fst)
              → ∥ Σ[ v ∶ CS.S ] (⟨ (v ∷ y ∷ []) ⊨ piFo ⟩♯
                                × ((v' : CS.S) → ⟨ (v' ∷ y ∷ []) ⊨ piFo ⟩♯ → v' ≡ v)) ∥♯[ ℓ ]
          wit y hy = ∣ πʟ y hy'
            , ( πʟ-graph y hy'
              , λ v' hv' → L≡ (piFo-val y my v' hv') ) ∣♯
            where
            my : y .fst ∈ᵗ M
            my = Mq.cut-out y hy .fst
            hy' : y .fst ∈ᵗ Sl.cut .fst
            hy' = Sl.cut-in y my (q⊆ (y .fst) (Mq.cut-out y hy .snd))

      private module Vq = Of valR using ( table; table-in; table-out )

      val≡π : Vq.table .fst ≡ C.π q
      val≡π = extensionalV {a = Vq.table .fst} {b = C.π q} (λ w → hProp♯≡ (fwd w) (bwd w))
        where
        fwd : (w : S) → w ∈ᵗ Vq.table .fst → w ∈ᵗ C.π q
        fwd w hw = rec♯ ((w ∈ C.π q) .fst) ((w ∈ C.π q) .snd) read (Vq.table-out wS hw)
          where
          wS : CS.S
          wS = w , isL-trans {x = Vq.table .fst} {y = w} hw (Vq.table .snd)

          read : Σ[ y ∶ CS.S ] ((y .fst ∈ᵗ Mq.cut .fst) × ⟨ (wS ∷ y ∷ []) ⊨ piFo ⟩♯)
               → w ∈ᵗ C.π q
          read (y , (hy , h)) =
            subst (λ t → t ∈ᵗ C.π q)
              (sym (piFo-val y (Mq.cut-out y hy .fst) wS h))
              (C.π∈-fwd q (y .fst) (Mq.cut-out y hy .snd) (Mq.cut-out y hy .fst))

        bwd : (w : S) → w ∈ᵗ C.π q → w ∈ᵗ Vq.table .fst
        bwd w hw = rec♯ ((w ∈ Vq.table .fst) .fst) ((w ∈ Vq.table .fst) .snd) read (π-mem-out q w hw)
          where
          read : Σ[ y ∶ S ] ((y ∈ᵗ q) × (y ∈ᵗ M) × (C.π y ≡ w)) → w ∈ᵗ Vq.table .fst
          read (y , (y∈q , y∈M , e)) =
            subst (λ t → t ∈ᵗ Vq.table .fst) e
              (Vq.table-in yS (πʟ yS hy') hy (πʟ-graph yS hy'))
            where
            yS : CS.S
            yS = up y y∈M
            hy : yS .fst ∈ᵗ Mq.cut .fst
            hy = Mq.cut-in yS y∈M y∈q
            hy' : yS .fst ∈ᵗ Sl.cut .fst
            hy' = Sl.cut-in yS y∈M (q⊆ y y∈q)

      πq-isL : ⟨ isL (C.π q) ⟩
      πq-isL = subst (λ t → ⟨ isL t ⟩) val≡π (Vq.table .snd)

      good : (mq' : q ∈ᵗ M) → ⟨ ((C.π q , πq-isL) ∷ up q mq' ∷ []) ⊨ piFo ⟩♯
      good mq' = subst (λ q' → ⟨ ((C.π q , πq-isL) ∷ q' ∷ []) ⊨ piFo ⟩♯) (L≡ refl)
        (piFo-in (C.π q , πq-isL) qS Tab Tab-correct (complete-of qS cl)
          (valueIs-of qS mq cl (C.π q , πq-isL) refl))
```

</div>
</details>

```agda
  good-at : (δ : S) → IsOrd δ → (q : S) → Good δ q
  good-at = ∈-induction Pg nullPg go
    where
    Pg : S → hProp (ℓ-suc ℓ)
    Pg δ = (IsOrd δ → (q : S) → Good δ q)
         , isPropΠ λ _ → isPropΠ λ q → isPropGood δ q

    nullPg : (δ : S) → isNull ℓ (Pg δ)
    nullPg δ P d f oδ q = nullGood δ q P d (λ p → f p oδ q)

    go : (δ : S) → ((δ' : S) → δ' ∈ᵗ δ → IsOrd δ' → (q : S) → Good δ' q)
       → IsOrd δ → (q : S) → Good δ q
    go δ IH oδ q mq q∈Lδ =
      rec♯ (Good δ q , isPropGood δ q) (nullGood δ q) read (Lset-out δ q q∈Lδ) mq q∈Lδ
      where
      read : Σ[ δ' ∶ S ] ((δ' ∈ᵗ δ) × (q ∈ᵗ 𝒟ₒ (Lset δ'))) → Good δ q
      read (δ' , (δ'∈δ , q∈𝒟)) _ _ = A.πq-isL , A.good
        where
        oδ' : IsOrd δ'
        oδ' = mem-ord {A = δ} oδ δ' δ'∈δ
        module A = Step.At δ' oδ' (IH δ' δ'∈δ oδ') q mq (λ y y∈q → 𝒟ₒ∋⊆ (Lset δ') q q∈𝒟 y y∈q)
          using ( πq-isL; good )

  π-isL : (y : S) → y ∈ᵗ M → ⟨ isL (C.π y) ⟩
  π-isL y y∈M = rec♯ (isL (C.π y)) (nullIsL (C.π y)) go (Mʟ .snd)
    where
    go : Σ[ α ∶ S ] (IsOrd α × (M ∈ᵗ Lset α)) → ⟨ isL (C.π y) ⟩
    go (α , (oα , M∈Lα)) =
      good-at α oα y y∈M (Lset-trans α {x = M} {y = y} y∈M M∈Lα) .fst

  πX-isL : (x : S) → x ∈ᵗ C.πX → ⟨ isL x ⟩
  πX-isL x x∈πX = rec♯ (isL x) (nullIsL x) go (C.πX-member x x∈πX)
    where
    go : Σ[ y ∶ S ] ((y ∈ᵗ M) × (C.π y ≡ x)) → ⟨ isL x ⟩
    go (y , (y∈M , e)) = subst (λ w → ⟨ isL w ⟩) e (π-isL y y∈M)
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Telescope (lam : S) (ordλ : IsOrd lam)
  (succλ : (d : S) → d ∈ᵗ lam → sucV d ∈ᵗ lam)
  (X : S) (X⊆L : (x : S) → x ∈ᵗ X → x ∈ᵗ Lset lam)
  (∅∈λ : ∅ ∈ᵗ lam) where
```
</summary>
<div class="submodule-fold-content">

```agda
  module HS = HullStage lam ordλ succλ X X⊆L ∅∈λ using ( M )
  module HSH = HullStage.H lam ordλ succλ X X⊆L ∅∈λ
    using ( ∅∈Lsetα; hull-member; X⊆M; Hull⊆L )
  open HullStage.H.T lam ordλ succλ X X⊆L ∅∈λ public
    using ( Code; base; wit; val; vals; search; search-least; Sat; Hull; val-wit; val-unsat )
  open HullStage.H.T lam ordλ succλ X X⊆L ∅∈λ using ( inHull; _⊨₀_ )

  SL : Type (ℓ-suc ℓ)
  SL = HullStage.ASt.SL lam ordλ succλ X X⊆L ∅∈λ

  From : {k : ℕ} → CS.S → Vec SL k → Type (ℓ-suc ℓ)
  From {k} Z vs = (i : Fin k) → (lookup i vs) .fst ∈ᵗ Z .fst

  Searched : CS.S → S → Type (ℓ-suc ℓ)
  Searched Z z = Σ[ k ∶ ℕ ] Σ[ ψ ∶ Formula (⊥* {ℓ}) (suc k) ] Σ[ vs ∶ Vec SL k ]
                 Σ[ w ∶ Sat k ψ vs ] (From Z vs × (z ≡ (search k ψ vs w) .fst))

  Reads : CS.S → S → Type (ℓ-suc ℓ)
  Reads Z z = (z ∈ᵗ Z .fst) ⊎ ((z ≡ ∅) ⊎ Searched Z z)
```

```agda
  record StepPack : Type (ℓ-suc (ℓ-suc ℓ)) where
    field
      Φ       : CS.S → CS.S
      ΦFo     : Formula CS.S 2
      defines : (Z : CS.S) → ⟨ (Φ Z ∷ Z ∷ []) ⊨ ΦFo ⟩♯
      only    : (Z Z' : CS.S) → ⟨ (Z' ∷ Z ∷ []) ⊨ ΦFo ⟩♯ → Z' ≡ Φ Z
      grows   : (Z : CS.S) (z : S) → z ∈ᵗ Z .fst → z ∈ᵗ (Φ Z) .fst
      junk    : (Z : CS.S) → ∅ ∈ᵗ (Φ Z) .fst
      least   : (Z : CS.S) (k : ℕ) (ψ : Formula (⊥* {ℓ}) (suc k)) (vs : Vec SL k)
              → From Z vs → (w : Sat k ψ vs) → (search k ψ vs w) .fst ∈ᵗ (Φ Z) .fst
      out     : (Z : CS.S) → ((z : S) → z ∈ᵗ Z .fst → z ∈ᵗ Lset lam)
              → (z : S) → z ∈ᵗ (Φ Z) .fst → ∥ Reads Z z ∥♯[ ℓ ]
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module HullIter (X-isL : ⟨ isL X ⟩) (P : StepPack) where
```
</summary>
<div class="submodule-fold-content">

```agda
    open StepPack P

    Xʟ : CS.S
    Xʟ = X , X-isL

    module It = Iterate Xʟ ΦFo Φ defines only
      using ( it; module Closure; iterUnion; iterUnion-in; iterUnion-out; iter; iter-in; iter-out; ω-num; Num )
    module Cl = It.Closure (λ Z z → grows Z (z .fst)) using ( it-up )

    hullStep : ℕ → CS.S
    hullStep = It.it

    hullStep-suc : (n : ℕ) → hullStep (suc n) ≡ Φ (hullStep n)
    hullStep-suc n = refl

    hullStep-≤ : (n n' : ℕ) → n ≤ n' → (z : S)
               → z ∈ᵗ (hullStep n) .fst → z ∈ᵗ (hullStep n') .fst
    hullStep-≤ n n' (k , e) z h =
      subst (λ m → z ∈ᵗ (hullStep m) .fst) e (Cl.it-up n k (z , zL) h)
      where
      zL : ⟨ isL z ⟩
      zL = isL-trans {x = (hullStep n) .fst} {y = z} h ((hullStep n) .snd)

    mutual
      depth : Code → ℕ
      depth (base m) = 0
      depth (wit k ψ cs) = suc (depths cs)

      depths : {m : ℕ} → Vec Code m → ℕ
      depths [] = 0
      depths (c ∷ cs) = max (depth c) (depths cs)
```

```agda
    SatP : (k : ℕ) → Formula (⊥* {ℓ}) (suc k) → Vec SL k → hProp (ℓ-suc ℓ)
    SatP k ψ vs = ∥ Σ[ a ∶ SL ] ⟨ (a ∷ vs) ⊨₀ ψ ⟩♯ ∥♯ₚ[ ℓ ]

    mutual
      hullStep-in : (c : Code) → (val c) .fst ∈ᵗ (hullStep (depth c)) .fst
      hullStep-in (base m) = member X m
      hullStep-in (wit k ψ cs) =
        byCases (SatP k ψ (vals cs)) (((val (wit k ψ cs)) .fst ∈ (hullStep (suc (depths cs))) .fst) .fst)
          (((val (wit k ψ cs)) .fst ∈ (hullStep (suc (depths cs))) .fst) .snd) inSat inUnsat
        where
        n : ℕ
        n = depths cs
        inSat : Sat k ψ (vals cs) → (val (wit k ψ cs)) .fst ∈ᵗ (hullStep (suc n)) .fst
        inSat w = subst (λ z → z .fst ∈ᵗ (hullStep (suc n)) .fst) (sym (val-wit k ψ cs w))
          (least (hullStep n) k ψ (vals cs) (vals-in cs) w)
        inUnsat : (Sat k ψ (vals cs) → ⊥₀) → (val (wit k ψ cs)) .fst ∈ᵗ (hullStep (suc n)) .fst
        inUnsat h = subst (λ z → z .fst ∈ᵗ (hullStep (suc n)) .fst) (sym (val-unsat k ψ cs h))
          (junk (hullStep n))

      vals-in : {m : ℕ} (cs : Vec Code m) → From (hullStep (depths cs)) (vals cs)
      vals-in (c ∷ cs) zero =
        hullStep-≤ (depth c) (max (depth c) (depths cs)) left-≤-max ((val c) .fst) (hullStep-in c)
      vals-in (c ∷ cs) (suc i) =
        hullStep-≤ (depths cs) (max (depth c) (depths cs)) right-≤-max
          ((lookup i (vals cs)) .fst) (vals-in cs i)
```

```agda
    private
      choose : {k : ℕ} (vs : Vec SL k)
             → ((i : Fin k) → (lookup i vs) .fst ∈ᵗ Hull)
             → ∥ Σ[ cs ∶ Vec Code k ] (vals cs ≡ vs) ∥♯[ ℓ ]
      choose [] h = ∣ [] , refl ∣♯
      choose (v ∷ vs) h = bind♯ (HSH.hull-member (v .fst) (h zero)) (λ { (c , ec) → map♯
        (λ { (cs , ecs) → (c ∷ cs)
           , cong₂ _∷_ (Σ≡Prop (λ z → (z ∈ Lset lam) .fst .snd) ec) ecs })
        (choose vs (λ i → h (suc i))) })

      search-val : (k : ℕ) (ψ : Formula (⊥* {ℓ}) (suc k)) (cs : Vec Code k) (vs : Vec SL k)
                 → vals cs ≡ vs → (w : Sat k ψ vs) → (search k ψ vs w) .fst ∈ᵗ Hull
      search-val k ψ cs vs e w =
        J (λ vs' e' → (w' : Sat k ψ vs') → (search k ψ vs' w') .fst ∈ᵗ Hull)
          (λ w' → subst (λ z → z .fst ∈ᵗ Hull) (val-wit k ψ cs w') (inHull (wit k ψ cs)))
          e w

      junk∈Hull : ∅ ∈ᵗ Hull
      junk∈Hull = subst (λ z → z .fst ∈ᵗ Hull) (val-unsat 0 ⊥̇ [] unsat) (inHull (wit 0 ⊥̇ []))
        where
        unsat : Sat 0 ⊥̇ [] → ⊥₀
        unsat = absurd♯ (λ { (a , h) → ⊥*-rec h })
```

```agda
    hullStep⊆Hull : (n : ℕ) (z : S) → z ∈ᵗ (hullStep n) .fst → z ∈ᵗ Hull
    hullStep⊆Hull 0 z h = HSH.X⊆M z h
    hullStep⊆Hull (suc n) z h = rec♯ ((z ∈ Hull) .fst) ((z ∈ Hull) .snd) read
      (out (hullStep n) (λ z' hz' → HSH.Hull⊆L z' (hullStep⊆Hull n z' hz')) z h)
      where
      read : Reads (hullStep n) z → z ∈ᵗ Hull
      read (inl h') = hullStep⊆Hull n z h'
      read (inr (inl e)) = subst (λ t → t ∈ᵗ Hull) (sym e) junk∈Hull
      read (inr (inr (k , ψ , vs , w , from , e))) =
        subst (λ t → t ∈ᵗ Hull) (sym e)
          (rec♯ (((search k ψ vs w) .fst ∈ Hull) .fst) (((search k ψ vs w) .fst ∈ Hull) .snd)
            (λ { (cs , ecs) → search-val k ψ cs vs ecs w })
            (choose vs (λ i → hullStep⊆Hull n ((lookup i vs) .fst) (from i))))

    hullL : CS.S
    hullL = It.iterUnion

    hullL-spec : hullL .fst ≡ Hull
    hullL-spec = extensionalV {a = hullL .fst} {b = Hull} (λ z → hProp♯≡ (fwd z) (bwd z))
      where
      fwd : (z : S) → z ∈ᵗ hullL .fst → z ∈ᵗ Hull
      fwd z h = rec♯ ((z ∈ Hull) .fst) ((z ∈ Hull) .snd)
        (λ { (n , hn) → hullStep⊆Hull n z hn })
        (It.iterUnion-out (z , isL-trans {x = hullL .fst} {y = z} h (hullL .snd)) h)

      bwd : (z : S) → z ∈ᵗ Hull → z ∈ᵗ hullL .fst
      bwd z h = rec♯ ((z ∈ hullL .fst) .fst) ((z ∈ hullL .fst) .snd)
        (λ { (c , ec) → It.iterUnion-in (depth c) zS
               (subst (λ t → t ∈ᵗ (hullStep (depth c)) .fst) ec (hullStep-in c)) })
        (HSH.hull-member z h)
        where
        zS : CS.S
        zS = z , Lset→isL lam ordλ z (HSH.Hull⊆L z h)

    M-isL : ⟨ isL HS.M ⟩
    M-isL = subst (λ t → ⟨ isL t ⟩) hullL-spec (hullL .snd)
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Build where
```
</summary>
<div class="submodule-fold-content">

```agda
    λ-isL : ⟨ isL lam ⟩
    λ-isL = isL-ord lam ordλ

    A : CS.S
    A = LsetS lam ordλ

    module SM = SatGraph A using ( pairs; pairs-in; pairs-out; valOf; valOf≡ )
    module DA = DefOf (Lset lam) using ( ι; _⊨ᵐ_; 𝒮M; module SemanticsM )

    C₀ : CS.S
    C₀ = AllCodes ∅ʟ

    Rel : CS.S
    Rel = relL lam λ-isL ordλ

    wL : SWO♯ SL
    wL = orderAt lam ordλ

    relOf-at : SL → SL → Type (ℓ-suc ℓ)
    relOf-at = relOf wL

    pr-snd-isL : (a b : V♯) → ⟨ isL (pr a b) ⟩ → ⟨ isL b ⟩
    pr-snd-isL a b h =
      isL-trans {x = ⁅ a , b ⁆} {y = b} (pair← {a = a} {b = b} {z = b} ∣ inr refl ∣♯)
        (isL-trans {x = pr a b} {y = ⁅ a , b ⁆}
          (pair← {a = ⁅ a ⁆s} {b = ⁅ a , b ⁆} {z = ⁅ a , b ⁆} ∣ inr refl ∣♯) h)

    nn : ℕ → CS.S
    nn k = # k , numL k
```

```agda
    ε′ : ⊥* {ℓ} → ⟪ Lset lam ⟫
    ε′ = ⊥*-rec

    sat-bridge : (k : ℕ) (χ : Formula (⊥* {ℓ}) k) (δ : Vec SL k)
               → (δ ⊨₀ χ) ≡ (δ DA.⊨ᵐ mapFo ε′ χ)
    sat-bridge k χ δ =
        cong (λ κ → let module I = DA.SemanticsM.At (⊥* {ℓ}) κ in δ I.⊨ χ)
          (funExt (λ b → ⊥*-rec b))
      ∙ sym (⊨-map DA.𝒮M ε′ DA.ι χ δ)

    opaque
      keyOf : (k : ℕ) → Formula (⊥* {ℓ}) k → CS.S
      keyOf k χ = keyS A (mapFo ε′ χ)

      keyOf∈ : (k : ℕ) (χ : Formula (⊥* {ℓ}) k) → (keyOf k χ) .fst ∈ᵗ (AllCodes A) .fst
      keyOf∈ k χ = key∈AllCodes A (mapFo ε′ χ)

      keyOf≡ : (k : ℕ) (χ : Formula (⊥* {ℓ}) k) → keyOf k χ ≡ keyS A (mapFo ε′ χ)
      keyOf≡ k χ = refl

      keyOf-fst : (k : ℕ) (χ : Formula (⊥* {ℓ}) k)
                → (keyOf k χ) .fst ≡ pr (# k) ((limitCode χ) .fst)
      keyOf-fst k χ = cong (pr (# k)) (cong VCode.⌜_⌝
        ( mapFo-comp ε′ ⟪ Lset lam ⟫↪ χ
        ∙ cong (λ f → mapFo f χ) (funExt (λ b → ⊥*-rec b)) ))
```

```agda
    Tof : (k : ℕ) → Formula (⊥* {ℓ}) k → CS.S
    Tof k χ = SM.valOf (keyOf k χ) (keyOf∈ k χ)

    Tof-pair : (k : ℕ) (χ : Formula (⊥* {ℓ}) k)
             → pr ((keyOf k χ) .fst) ((Tof k χ) .fst) ∈ᵗ SM.pairs .fst
    Tof-pair k χ = SM.pairs-in (keyOf k χ) (keyOf∈ k χ)

    valOf-same : (x : CS.S) (m : x .fst ∈ᵗ (AllCodes A) .fst) (k : ℕ) (χ : Formula (⊥* {ℓ}) k)
               → x .fst ≡ (keyOf k χ) .fst → SM.valOf x m ≡ Tof k χ
    valOf-same x m k χ e =
      J (λ x' e' → (m' : x' .fst ∈ᵗ (AllCodes A) .fst) → SM.valOf x m ≡ SM.valOf x' m')
        (λ m' → cong (SM.valOf x) ((x .fst ∈ (AllCodes A) .fst) .fst .snd m m'))
        (L≡ {x = x} {y = keyOf k χ} e) (keyOf∈ k χ)

    sat-at : (k : ℕ) (χ : Formula (⊥* {ℓ}) k) (δ : Vec SL k) (z : CS.S)
           → z .fst ≡ graph A δ → (z CS.∈ˢ Tof k χ) ≡ (δ ⊨₀ χ)
    sat-at k χ δ z qz =
        cong (z CS.∈ˢ_) (SM.valOf≡ (keyOf k χ) (keyOf∈ k χ))
      ∙ val-sat A (mapFo ε′ χ) (keyOf k χ) (keyOf∈ k χ) (cong (λ p → p .fst) (keyOf≡ k χ)) δ z qz
      ∙ sym (sat-bridge k χ δ)
```

```agda
    opaque
      keyIn : ∀ {n} → Fin n → Fin n → Formula CS.S n
      keyIn s a = (var s ∈̇ con C₀)
                ∧̇ ∃̇ ( sucAtL (suc a) zero
                     ∧̇ ∃̇ (prAtL (suc (suc s)) (suc zero) zero) )

    module KeyIn {n : ℕ} (s a : Fin n) (γ : Vec CS.S n) (k : ℕ)
                 (qa : (lookup a γ) .fst ≡ # k) where
      private
        Target : hProp (ℓ-suc ℓ)
        Target = ∥ Σ[ c ∶ V♯ ] ((lookup s γ) .fst ≡ pr (# (suc k)) c) ∥♯ₚ[ ℓ ]

      opaque
        unfolding keyIn

        keyIn-in : (lookup s γ) .fst ∈ᵗ C₀ .fst → (c : V♯)
                 → (lookup s γ) .fst ≡ pr (# (suc k)) c → ⟨ γ ⊨ keyIn s a ⟩♯
        keyIn-in h c q = h , ∣ numAt , ( hsuc , ∣ cS , hpr ∣♯ ) ∣♯
          where
          numAt : CS.S
          numAt = nn (suc k)
          cS : CS.S
          cS = c , pr-snd-isL (# (suc k)) c
                     (subst (λ u → ⟨ isL u ⟩) q (isL-trans h (C₀ .snd)))
          hsuc : ⟨ (numAt ∷ γ) ⊨ sucAtL (suc a) zero ⟩♯
          hsuc = subst ⟨_⟩♯ (sym (sucAtL-adequate (suc a) zero (numAt ∷ γ)))
            (cong sucV (sym qa))
          hpr : ⟨ (cS ∷ numAt ∷ γ) ⊨ prAtL (suc (suc s)) (suc zero) zero ⟩♯
          hpr = subst ⟨_⟩♯
            (sym (prAtL-adequate (suc (suc s)) (suc zero) zero (cS ∷ numAt ∷ γ))) q

        keyIn-out : ⟨ γ ⊨ keyIn s a ⟩♯
                  → ((lookup s γ) .fst ∈ᵗ C₀ .fst)
                  × ∥ Σ[ c ∶ V♯ ] ((lookup s γ) .fst ≡ pr (# (suc k)) c) ∥♯[ ℓ ]
        keyIn-out (h , hk) = h , rec♯ Target (isNull∥∥♯ _) atNum hk
          where
          atNum : Σ[ z ∶ CS.S ] ( ⟨ (z ∷ γ) ⊨ sucAtL (suc a) zero ⟩♯
                                × ⟨ (z ∷ γ) ⊨ ∃̇ (prAtL (suc (suc s)) (suc zero) zero) ⟩♯ )
                → ∥ Σ[ c ∶ V♯ ] ((lookup s γ) .fst ≡ pr (# (suc k)) c) ∥♯[ ℓ ]
          atNum (z , (hs , hc)) = map♯
            (λ { (c , hp) → c .fst
               , ( subst ⟨_⟩♯ (prAtL-adequate (suc (suc s)) (suc zero) zero (c ∷ z ∷ γ)) hp
                 ∙ cong (λ u → pr u (c .fst)) (qz ∙ cong sucV qa) ) })
            hc
            where
            qz : z .fst ≡ sucV ((lookup a γ) .fst)
            qz = subst ⟨_⟩♯ (sucAtL-adequate (suc a) zero (z ∷ γ)) hs
```

```agda
    Env : CS.S → CS.S → CS.S → CS.S → CS.S → CS.S → CS.S → Vec CS.S 7
    Env T e' e s k w Z = T ∷ e' ∷ e ∷ s ∷ k ∷ w ∷ Z ∷ []

    opaque
      minFo : Formula CS.S 7
      minFo = ∀̇∈ (con A)
        ( (∃̇ ( consAtL i0 i1 i4 ∧̇ (var i0 ∈̇ var i2) )) ⇒̇ ¬̇ (appC Rel i0 i6) )

      bodyFo : Formula CS.S 7
      bodyFo = (var i4 ∈̇ con ωʟ)
            ∧̇ ( keyIn i3 i4
            ∧̇ ( envOverAt i2 i4 i6
            ∧̇ ( consAtL i1 i5 i2
            ∧̇ ( appC SM.pairs i3 i0
            ∧̇ ( (var i1 ∈̇ var i0)
            ∧̇ ( (var i5 ∈̇ con A)
            ∧̇ minFo ))))))
```

```agda
    module BodyRd (T e' e s k w Z : CS.S) where
      γ₇ : Vec CS.S 7
      γ₇ = Env T e' e s k w Z

      Min : {m : ℕ} (g : Fin m → V♯) → Type (ℓ-suc ℓ)
      Min g = (w' : CS.S) → w' .fst ∈ᵗ A .fst → (e'' : CS.S)
            → e'' .fst ≡ env (cons (w' .fst) g) → e'' .fst ∈ᵗ T .fst
            → pr (w' .fst) (w .fst) ∈ᵗ Rel .fst → ⊥₀

      opaque
        unfolding bodyFo

        b-num : ⟨ γ₇ ⊨ bodyFo ⟩♯ → k .fst ∈ᵗ ωʟ .fst
        b-num h = h .fst

        b-key : ⟨ γ₇ ⊨ bodyFo ⟩♯ → ⟨ γ₇ ⊨ keyIn i3 i4 ⟩♯
        b-key h = h .snd .fst

        b-env : ⟨ γ₇ ⊨ bodyFo ⟩♯ → ⟨ γ₇ ⊨ envOverAt i2 i4 i6 ⟩♯
        b-env h = h .snd .snd .fst

        b-cons : {m : ℕ} (g : Fin m → V♯) → e .fst ≡ env g
               → ⟨ γ₇ ⊨ bodyFo ⟩♯ → e' .fst ≡ env (cons (w .fst) g)
        b-cons g hE h =
          subst ⟨_⟩♯ (consAtL-adequate i1 i5 i2 γ₇ g hE) (h .snd .snd .snd .fst)

        b-tab : ⟨ γ₇ ⊨ bodyFo ⟩♯ → pr (s .fst) (T .fst) ∈ᵗ SM.pairs .fst
        b-tab h = subst ⟨_⟩♯ (appC-adequate SM.pairs i3 i0 γ₇) (h .snd .snd .snd .snd .fst)

        b-mem : ⟨ γ₇ ⊨ bodyFo ⟩♯ → e' .fst ∈ᵗ T .fst
        b-mem h = h .snd .snd .snd .snd .snd .fst

        b-stage : ⟨ γ₇ ⊨ bodyFo ⟩♯ → w .fst ∈ᵗ A .fst
        b-stage h = h .snd .snd .snd .snd .snd .snd .fst

        b-min : {m : ℕ} (g : Fin m → V♯) → e .fst ≡ env g → ⟨ γ₇ ⊨ bodyFo ⟩♯ → Min g
        b-min g hE h w' hw' e'' qe hm hr =
          lower (h .snd .snd .snd .snd .snd .snd .snd w' hw' ∣ e'' , (hc , hm) ∣♯
            (subst ⟨_⟩♯ (sym (appC-adequate Rel i0 i6 (w' ∷ γ₇))) hr))
          where
          hc : ⟨ (e'' ∷ w' ∷ γ₇) ⊨ consAtL i0 i1 i4 ⟩♯
          hc = subst ⟨_⟩♯ (sym (consAtL-adequate i0 i1 i4 (e'' ∷ w' ∷ γ₇) g hE)) qe

        b-fill : {m : ℕ} (g : Fin m → V♯) → e .fst ≡ env g
               → k .fst ∈ᵗ ωʟ .fst → ⟨ γ₇ ⊨ keyIn i3 i4 ⟩♯ → ⟨ γ₇ ⊨ envOverAt i2 i4 i6 ⟩♯
               → e' .fst ≡ env (cons (w .fst) g) → pr (s .fst) (T .fst) ∈ᵗ SM.pairs .fst
               → e' .fst ∈ᵗ T .fst → w .fst ∈ᵗ A .fst → Min g
               → ⟨ γ₇ ⊨ bodyFo ⟩♯
        b-fill g hE c1 c2 c3 c4 c5 c6 c7 mn =
          c1 , c2 , c3
          , subst ⟨_⟩♯ (sym (consAtL-adequate i1 i5 i2 γ₇ g hE)) c4
          , subst ⟨_⟩♯ (sym (appC-adequate SM.pairs i3 i0 γ₇)) c5
          , c6 , c7
          , λ w' hw' hex hr → lift (absurd♯
              (λ { (e'' , (hc , hm)) → mn w' hw' e''
                     (subst ⟨_⟩♯ (consAtL-adequate i0 i1 i4 (e'' ∷ w' ∷ γ₇) g hE) hc) hm
                     (subst ⟨_⟩♯ (appC-adequate Rel i0 i6 (w' ∷ γ₇)) hr) })
              hex)
```

```agda
    opaque
      witFo : Formula CS.S 2
      witFo = ∃̇ (∃̇ (∃̇ (∃̇ (∃̇ bodyFo))))

      witFo-in : (w Z T e' e s k : CS.S) → ⟨ Env T e' e s k w Z ⊨ bodyFo ⟩♯
               → ⟨ (w ∷ Z ∷ []) ⊨ witFo ⟩♯
      witFo-in w Z T e' e s k h = ∣ k , ∣ s , ∣ e , ∣ e' , ∣ T , h ∣♯ ∣♯ ∣♯ ∣♯ ∣♯

      witFo-out : (w Z : CS.S) → ⟨ (w ∷ Z ∷ []) ⊨ witFo ⟩♯
                → ∥ Σ[ T ∶ CS.S ] Σ[ e' ∶ CS.S ] Σ[ e ∶ CS.S ] Σ[ s ∶ CS.S ] Σ[ k ∶ CS.S ]
                     ⟨ Env T e' e s k w Z ⊨ bodyFo ⟩♯ ∥♯[ ℓ ]
      witFo-out w Z h = bind♯ h (λ { (k , hk) → bind♯ hk (λ { (s , hs) →
        bind♯ hs (λ { (e , he) → bind♯ he (λ { (e' , he') → map♯
          (λ { (T , hT) → T , e' , e , s , k , hT }) he' }) }) }) })
```

```agda
    LeastWitness : CS.S → CS.S → CS.S → CS.S → Type (ℓ-suc ℓ)
    LeastWitness Z e s z =
      ∥ Σ[ T ∶ CS.S ] Σ[ e' ∶ CS.S ] Σ[ k ∶ CS.S ]
          ⟨ Env T e' e s k z Z ⊨ bodyFo ⟩♯ ∥♯[ ℓ ]

    private
      ρ₉ : Fin 7 → Fin 9
      ρ₉ zero = i0
      ρ₉ (suc zero) = i1
      ρ₉ (suc (suc zero)) = i4
      ρ₉ (suc (suc (suc zero))) = i5
      ρ₉ (suc (suc (suc (suc zero)))) = i2
      ρ₉ (suc (suc (suc (suc (suc zero))))) = i6
      ρ₉ (suc (suc (suc (suc (suc (suc zero)))))) = i3

      Γ₉ : (T e' k Z e s z p q : CS.S) → Vec CS.S 9
      Γ₉ T e' k Z e s z p q = T ∷ e' ∷ k ∷ Z ∷ e ∷ s ∷ z ∷ p ∷ q ∷ []

      ag₉ : (T e' k Z e s z p q : CS.S)
          → Ren.Agrees ρ₉ (Γ₉ T e' k Z e s z p q) (Env T e' e s k z Z)
      ag₉ T e' k Z e s z p q zero = refl
      ag₉ T e' k Z e s z p q (suc zero) = refl
      ag₉ T e' k Z e s z p q (suc (suc zero)) = refl
      ag₉ T e' k Z e s z p q (suc (suc (suc zero))) = refl
      ag₉ T e' k Z e s z p q (suc (suc (suc (suc zero)))) = refl
      ag₉ T e' k Z e s z p q (suc (suc (suc (suc (suc zero))))) = refl
      ag₉ T e' k Z e s z p q (suc (suc (suc (suc (suc (suc zero)))))) = refl

      body₉ : Formula CS.S 9
      body₉ = renameFo ρ₉ bodyFo

      body₉-read : (T e' k Z e s z p q : CS.S)
                 → ⟨ Γ₉ T e' k Z e s z p q ⊨ body₉ ⟩♯
                 ≡ ⟨ Env T e' e s k z Z ⊨ bodyFo ⟩♯
      body₉-read T e' k Z e s z p q =
        cong ⟨_⟩♯ (Ren.⊨-rename ρ₉ bodyFo (Γ₉ T e' k Z e s z p q)
                    (Env T e' e s k z Z) (ag₉ T e' k Z e s z p q))
```

```agda
    opaque
      leastWitnessFo : Formula CS.S 6
      leastWitnessFo = ∃̇ (∃̇ (∃̇ body₉))

      leastWitness-in : (Z e s z p q : CS.S) → LeastWitness Z e s z
                      → ⟨ (Z ∷ e ∷ s ∷ z ∷ p ∷ q ∷ []) ⊨ leastWitnessFo ⟩♯
      leastWitness-in Z e s z p q = rec♯
        (((Z ∷ e ∷ s ∷ z ∷ p ∷ q ∷ []) ⊨ leastWitnessFo) .fst)
        (((Z ∷ e ∷ s ∷ z ∷ p ∷ q ∷ []) ⊨ leastWitnessFo) .snd)
        (λ { (T , e' , k , h) →
          ∣ k , ∣ e' , ∣ T , transport (sym (body₉-read T e' k Z e s z p q)) h ∣♯ ∣♯ ∣♯ })

      leastWitness-out : (Z e s z p q : CS.S)
                       → ⟨ (Z ∷ e ∷ s ∷ z ∷ p ∷ q ∷ []) ⊨ leastWitnessFo ⟩♯
                       → LeastWitness Z e s z
      leastWitness-out Z e s z p q h = bind♯ h at₁
        where
        at₃ : (k e' : CS.S) → Σ[ T ∶ CS.S ] ⟨ Γ₉ T e' k Z e s z p q ⊨ body₉ ⟩♯
            → LeastWitness Z e s z
        at₃ k e' (T , h') = ∣ T , e' , k , transport (body₉-read T e' k Z e s z p q) h' ∣♯
        at₂ : (k : CS.S) → Σ[ e' ∶ CS.S ] ∥ Σ[ T ∶ CS.S ] ⟨ Γ₉ T e' k Z e s z p q ⊨ body₉ ⟩♯ ∥♯[ ℓ ]
            → LeastWitness Z e s z
        at₂ k (e' , h') = bind♯ h' (at₃ k e')
        at₁ : Σ[ k ∶ CS.S ] ∥ Σ[ e' ∶ CS.S ] ∥ Σ[ T ∶ CS.S ]
                ⟨ Γ₉ T e' k Z e s z p q ⊨ body₉ ⟩♯ ∥♯[ ℓ ] ∥♯[ ℓ ]
            → LeastWitness Z e s z
        at₁ (k , h') = bind♯ h' (at₂ k)
```

```agda
    private
      decode-num : (q : CS.S) → q .fst ∈ᵗ ωʟ .fst → ∥ Σ[ n ∶ ℕ ] (q .fst ≡ # n) ∥♯[ ℓ ]
      decode-num q h = map♯ (λ { (n , e) → lower n , (e ∙ numeralL-fst (lower n)) })
        (subst ⟨_⟩♯ (ω-specL q) h)

    LeastWitnessData : CS.S → CS.S → CS.S → Type (ℓ-suc ℓ)
    LeastWitnessData Z e s =
      Σ[ n ∶ ℕ ] Σ[ g ∶ (Fin n → ⟪ Z .fst ⟫) ]
        ((e .fst ≡ env (λ i → ⟪ Z .fst ⟫↪ (g i))) × (s .fst ∈ᵗ Lset ω))
```

```agda
    opaque
      leastWitness-data : (Z e s z : CS.S) → LeastWitness Z e s z
                        → ∥ LeastWitnessData Z e s ∥♯[ ℓ ]
      leastWitness-data Z e s z =
        rec♯ (∥ LeastWitnessData Z e s ∥♯ₚ[ ℓ ]) (isNull∥∥♯ _) body
        where
        body : Σ[ T ∶ CS.S ] Σ[ e' ∶ CS.S ] Σ[ k ∶ CS.S ]
                 ⟨ Env T e' e s k z Z ⊨ bodyFo ⟩♯
             → ∥ LeastWitnessData Z e s ∥♯[ ℓ ]
        body (T , e' , k , hb) = map♯ at (decode-num k (BodyRd.b-num T e' e s k z Z hb))
          where
          at : Σ[ n ∶ ℕ ] (k .fst ≡ # n) → LeastWitnessData Z e s
          at (n , qk) = n , R.g , R.recovers , s∈Lω
            where
            γ : Vec CS.S 7
            γ = Env T e' e s k z Z
            module R = Recover Z n γ i2 i4 i6 qk refl (BodyRd.b-env T e' e s k z Z hb)
              using ( g; recovers )
            kr : ((s .fst) ∈ᵗ C₀ .fst) × ∥ Σ[ c ∶ V♯ ] (s .fst ≡ pr (# (suc n)) c) ∥♯[ ℓ ]
            kr = KeyIn.keyIn-out i3 i4 γ n qk (BodyRd.b-key T e' e s k z Z hb)
            s∈Lω : s .fst ∈ᵗ Lset ω
            s∈Lω = rec♯ ((s .fst ∈ Lset ω) .fst) ((s .fst ∈ Lset ω) .snd) read (kr .snd)
              where
              read : Σ[ c ∶ V♯ ] (s .fst ≡ pr (# (suc n)) c) → s .fst ∈ᵗ Lset ω
              read (c , qs) = rec♯ ((s .fst ∈ Lset ω) .fst) ((s .fst ∈ Lset ω) .snd)
                (λ { (χ , qc) → subst (λ w → w ∈ᵗ Lset ω) (sym qs)
                       (pr∈limit (# (suc n)) c (numeral∈limit (suc n))
                         (subst (λ w → w ∈ᵗ Lset ω) (sym qc) ((limitCode χ) .snd))) })
                (freeCode-out (suc n) c (subst (λ u → u ∈ᵗ C₀ .fst) qs (kr .fst)))

      witFo-leastWitness : (z Z : CS.S) → ⟨ (z ∷ Z ∷ []) ⊨ witFo ⟩♯
                         → ∥ Σ[ e ∶ CS.S ] Σ[ s ∶ CS.S ] LeastWitness Z e s z ∥♯[ ℓ ]
      witFo-leastWitness z Z h = map♯
        (λ { (T , e' , e , s , k , hb) → e , s , ∣ T , e' , k , hb ∣♯ })
        (witFo-out z Z h)
```

```agda
    private module WitnessBody (z T e' e s k Z : CS.S) (hb : ⟨ Env T e' e s k z Z ⊨ bodyFo ⟩♯) where
      module Rd = BodyRd T e' e s k z Z
        using ( b-num; b-env; b-cons; b-tab; b-mem; b-stage; b-min )

      h6 : e' .fst ∈ᵗ T .fst
      h6 = Rd.b-mem hb

      h7 : z .fst ∈ᵗ A .fst
      h7 = Rd.b-stage hb

      module AtNum (n : ℕ) (qk : k .fst ≡ # n) where
        module R = Recover Z n (Env T e' e s k z Z) i2 i4 i6 qk refl (Rd.b-env hb)
          using ( g; recovers )

        g′ : Fin n → V♯
        g′ i = ⟪ Z .fst ⟫↪ (R.g i)

        hE : e .fst ≡ env g′
        hE = R.recovers

    private module WitnessUnique (Z e s z T e' k : CS.S) (hb : ⟨ Env T e' e s k z Z ⊨ bodyFo ⟩♯) (z' T₂ e'₂ k₂ : CS.S) (hb₂ : ⟨ Env T₂ e'₂ e s k₂ z' Z ⊨ bodyFo ⟩♯) (n : ℕ) (qk : k .fst ≡ # n) where
      module A₁ = WitnessBody z T e' e s k Z hb
      module A₂ = WitnessBody z' T₂ e'₂ e s k₂ Z hb₂
      module N = A₁.AtNum n qk

      zS : SL
      zS = z .fst , A₁.h7

      z'S : SL
      z'S = z' .fst , A₂.h7

      e'≡ : e' .fst ≡ env (cons (z .fst) N.g′)
      e'≡ = A₁.Rd.b-cons N.g′ N.hE hb

      e'₂≡ : e'₂ .fst ≡ env (cons (z' .fst) N.g′)
      e'₂≡ = A₂.Rd.b-cons N.g′ N.hE hb₂

      T≡ : T .fst ≡ T₂ .fst
      T≡ =
        let p = SM.pairs-out s T (A₁.Rd.b-tab hb)
            q = SM.pairs-out s T₂ (A₂.Rd.b-tab hb₂)
        in p .snd ∙ cong (λ m → (SM.valOf s m) .fst)
          ((s .fst ∈ (AllCodes A) .fst) .fst .snd (p .fst) (q .fst)) ∙ sym (q .snd)

      not-below : (a b : CS.S) (ha : a .fst ∈ᵗ A .fst) (hb' : b .fst ∈ᵗ A .fst)
                  (Ta e'a ka : CS.S) (hba : ⟨ Env Ta e'a e s ka a Z ⊨ bodyFo ⟩♯)
                  (e'b : CS.S) → e'b .fst ≡ env (cons (b .fst) N.g′) → e'b .fst ∈ᵗ Ta .fst
                → relOf wL (b .fst , hb') (a .fst , ha) → ⊥₀
      not-below a b ha hb' Ta e'a ka hba e'b qe hm b<a =
        BodyRd.b-min Ta e'a e s ka a Z N.g′ N.hE hba b hb' e'b qe hm
          (relL-fill lam λ-isL ordλ (b .fst , hb') (a .fst , ha) b<a)

      result : z .fst ≡ z' .fst
      result = rec♯ ((z .fst ≡ z' .fst) , trunc (z .fst) (z' .fst))
        (nullPath (z .fst) (z' .fst)) go (SWO♯.tri∙ wL zS z'S)
        where
        go : Tri∙ (relOf wL zS z'S) (zS ≡ z'S) (relOf wL z'S zS) → z .fst ≡ z' .fst
        go (tri-lt h) = ⊥₀-rec (not-below z' z A₂.h7 A₁.h7 T₂ e'₂ k₂ hb₂ e' e'≡
                      (subst (λ t → e' .fst ∈ᵗ t) T≡ A₁.h6) h)
        go (tri-eq q) = cong (λ p → p .fst) q
        go (tri-gt h) = ⊥₀-rec (not-below z z' A₁.h7 A₂.h7 T e' k hb e'₂ e'₂≡
                      (subst (λ t → e'₂ .fst ∈ᵗ t) (sym T≡) A₂.h6) h)
```

```agda
    opaque
      leastWitness-unique : (Z e s z z' : CS.S) → LeastWitness Z e s z
                          → LeastWitness Z e s z' → z .fst ≡ z' .fst
      leastWitness-unique Z e s z z' l l' = rec♯ Goal nGoal (λ a → rec♯ Goal nGoal (λ b → inner a b) l') l
        where
        Goal : hProp (ℓ-suc ℓ)
        Goal = (z .fst ≡ z' .fst) , trunc (z .fst) (z' .fst)

        nGoal : isNull ℓ Goal
        nGoal = nullPath (z .fst) (z' .fst)

        inner : (Σ[ T ∶ CS.S ] Σ[ e' ∶ CS.S ] Σ[ k ∶ CS.S ]
                   ⟨ Env T e' e s k z Z ⊨ bodyFo ⟩♯)
              → (Σ[ T₂ ∶ CS.S ] Σ[ e'₂ ∶ CS.S ] Σ[ k₂ ∶ CS.S ]
                   ⟨ Env T₂ e'₂ e s k₂ z' Z ⊨ bodyFo ⟩♯)
              → z .fst ≡ z' .fst
        inner (T , e' , k , hb) (T₂ , e'₂ , k₂ , hb₂) =
          rec♯ Goal nGoal
            (λ { (n , qk) → WitnessUnique.result Z e s z T e' k hb z' T₂ e'₂ k₂ hb₂ n qk })
            (decode-num k (BodyRd.b-num T e' e s k z Z hb))
```

```agda
    ω-num : (q : CS.S) → q .fst ∈ᵗ ωʟ .fst → ∥ Σ[ n ∶ ℕ ] (q .fst ≡ # n) ∥♯[ ℓ ]
    ω-num q h = map♯ (λ { (n , e) → lower n , (e ∙ numeralL-fst (lower n)) })
      (subst ⟨_⟩♯ (ω-specL q) h)

    vecOf : {k : ℕ} → (Fin k → SL) → Vec SL k
    vecOf {0} f = []
    vecOf {suc k} f = f zero ∷ vecOf (λ i → f (suc i))

    lookup-vecOf : {k : ℕ} (f : Fin k → SL) (i : Fin k) → lookup i (vecOf f) ≡ f i
    lookup-vecOf {suc k} f zero = refl
    lookup-vecOf {suc k} f (suc i) = lookup-vecOf (λ j → f (suc j)) i
```

```agda
    module Least (Z : CS.S) (k : ℕ) (χ : Formula (⊥* {ℓ}) (suc k)) (vs : Vec SL k)
                 (from : From Z vs) (w₀ : Sat k χ vs) where
      P : SL → Ω♯ ℓ
      P a = (a ∷ vs) ⊨₀ χ

      a : SL
      a = search k χ vs w₀

      a-least : IsLeast wL P a
      a-least = search-least k χ vs w₀

      aS : CS.S
      aS = a .fst , Lset→isL lam ordλ (a .fst) (a .snd)

      g : Ix Z k
      g i = ∈-asFiber {z = (lookup i vs) .fst} {v = Z .fst} (from i) .fst

      g-val : (i : Fin k) → ⟪ Z .fst ⟫↪ (g i) ≡ (lookup i vs) .fst
      g-val i = ∈-asFiber {z = (lookup i vs) .fst} {v = Z .fst} (from i) .snd

      g′ : Fin k → V♯
      g′ i = ⟪ Z .fst ⟫↪ (g i)

      e : CS.S
      e = envS Z g

      ext : SL → CS.S
      ext b = envFor A (b ∷ vs)

      ext-graph : (b : SL) → (ext b) .fst ≡ env (cons (b .fst) g′)
      ext-graph b = envFor-graph A (b ∷ vs)
        ∙ cong env (funExt (λ { zero → refl ; (suc i) → sym (g-val i) }))

      ext-sat : (b : SL) → (ext b CS.∈ˢ Tof (suc k) χ) ≡ ((b ∷ vs) ⊨₀ χ)
      ext-sat b = sat-at (suc k) χ (b ∷ vs) (ext b) (envFor-graph A (b ∷ vs))

      sS : CS.S
      sS = keyOf (suc k) χ

      T : CS.S
      T = Tof (suc k) χ

      γ₇ : Vec CS.S 7
      γ₇ = Env T (ext a) e sS (nn k) aS Z

      c1 : ⟨ γ₇ ⊨ (var i4 ∈̇ con ωʟ) ⟩♯
      c1 = #∈ω k

      c2 : ⟨ γ₇ ⊨ keyIn i3 i4 ⟩♯
      c2 = KeyIn.keyIn-in i3 i4 γ₇ k refl
        (subst (λ u → u ∈ᵗ C₀ .fst) (sym (keyOf-fst (suc k) χ)) (freeCode-in (suc k) χ))
        ((limitCode χ) .fst) (keyOf-fst (suc k) χ)

      c3 : ⟨ γ₇ ⊨ envOverAt i2 i4 i6 ⟩♯
      c3 = envOverAt-transport (Z ∷ nn k ∷ e ∷ []) γ₇ i2 i1 i0 i2 i4 i6 refl refl refl
             (envOver Z g)

      c4 : (ext a) .fst ≡ env (cons (a .fst) g′)
      c4 = ext-graph a

      c5 : pr (sS .fst) (T .fst) ∈ᵗ SM.pairs .fst
      c5 = Tof-pair (suc k) χ

      c6 : (ext a) .fst ∈ᵗ T .fst
      c6 = subst ⟨_⟩♯ (sym (ext-sat a)) (a-least .fst)

      c7 : aS .fst ∈ᵗ A .fst
      c7 = a .snd

      c8 : BodyRd.Min T (ext a) e sS (nn k) aS Z g′
      c8 w' w'∈ e'' q hm hr = a-least .snd w'S sat lt'
        where
        w'S : SL
        w'S = w' .fst , w'∈
        lt' : relOf-at w'S a
        lt' = relL-rep lam λ-isL ordλ w'S a hr
        sat : ⟨ (w'S ∷ vs) ⊨₀ χ ⟩♯
        sat = subst ⟨_⟩♯ (ext-sat w'S)
                (subst (λ t → t ∈ᵗ T .fst) (q ∙ sym (ext-graph w'S)) hm)

      least : ⟨ (aS ∷ Z ∷ []) ⊨ witFo ⟩♯
      least = witFo-in aS Z T (ext a) e sS (nn k)
        (BodyRd.b-fill T (ext a) e sS (nn k) aS Z g′ refl c1 c2 c3 c4 c5 c6 c7 c8)
```

```agda
    module Out (Z : CS.S) (Z⊆ : (z : S) → z ∈ᵗ Z .fst → z ∈ᵗ Lset lam)
               (w T e' e s k : CS.S) (h : ⟨ Env T e' e s k w Z ⊨ bodyFo ⟩♯) where
      module Rd = BodyRd T e' e s k w Z
        using ( b-num; b-key; b-env; b-cons; b-tab; b-mem; b-stage; b-min )

      wS : SL
      wS = w .fst , Rd.b-stage h

      module AtNum (n : ℕ) (qk : k .fst ≡ # n) where
        s∈ : s .fst ∈ᵗ C₀ .fst
        s∈ = KeyIn.keyIn-out i3 i4 (Env T e' e s k w Z) n qk (Rd.b-key h) .fst

        module R = Recover Z n (Env T e' e s k w Z) i2 i4 i6 qk refl (Rd.b-env h)
          using ( g; recovers )

        g′ : Fin n → V♯
        g′ i = ⟪ Z .fst ⟫↪ (R.g i)

        vs : Vec SL n
        vs = vecOf (λ i → g′ i , Z⊆ (g′ i) (member (Z .fst) (R.g i)))

        vs-val : (i : Fin n) → (lookup i vs) .fst ≡ g′ i
        vs-val i = cong (λ p → p .fst)
          (lookup-vecOf (λ i → g′ i , Z⊆ (g′ i) (member (Z .fst) (R.g i))) i)

        from : From Z vs
        from i = subst (λ u → u ∈ᵗ Z .fst) (sym (vs-val i)) (member (Z .fst) (R.g i))

        hE : e .fst ≡ env g′
        hE = R.recovers

        ext : SL → CS.S
        ext b = envFor A (b ∷ vs)

        ext-graph : (b : SL) → (ext b) .fst ≡ env (cons (b .fst) g′)
        ext-graph b = envFor-graph A (b ∷ vs)
          ∙ cong env (funExt (λ { zero → refl ; (suc i) → vs-val i }))

        e'≡ : e' .fst ≡ (ext wS) .fst
        e'≡ = Rd.b-cons g′ hE h ∙ sym (ext-graph wS)

        module AtCode (χ : Formula (⊥* {ℓ}) (suc n)) (qs : s .fst ≡ (keyOf (suc n) χ) .fst) where
          P : SL → Ω♯ ℓ
          P b = (b ∷ vs) ⊨₀ χ

          ext-sat : (b : SL) → (ext b CS.∈ˢ Tof (suc n) χ) ≡ P b
          ext-sat b = sat-at (suc n) χ (b ∷ vs) (ext b) (envFor-graph A (b ∷ vs))

          module AtTable (qT : T .fst ≡ (Tof (suc n) χ) .fst) where
            sat : ⟨ P wS ⟩♯
            sat = subst ⟨_⟩♯ (ext-sat wS)
              (subst2 (λ u t → u ∈ᵗ t) e'≡ qT (Rd.b-mem h))

            min : (b : SL) → ⟨ P b ⟩♯ → relOf-at b wS → ⊥₀
            min b pb lt = Rd.b-min g′ hE h bS (b .snd) (ext b) (ext-graph b) hm
              (relL-fill lam λ-isL ordλ b wS lt)
              where
              bS : CS.S
              bS = b .fst , Lset→isL lam ordλ (b .fst) (b .snd)
              hm : (ext b) .fst ∈ᵗ T .fst
              hm = subst (λ t → (ext b) .fst ∈ᵗ t) (sym qT) (subst ⟨_⟩♯ (sym (ext-sat b)) pb)

            w₀ : Sat n χ vs
            w₀ = ∣ wS , sat ∣♯

            isSetSL : isSet SL
            isSetSL = isSetΣ trunc (λ x → isProp→isSet ((x ∈ Lset lam) .fst .snd))

            sheafSL : isSheaf ℓ SL
            sheafSL = isSheafΣnull isSheafV♯ (λ x → (x ∈ Lset lam) .fst) (λ x → (x ∈ Lset lam) .snd)

            searched : Searched Z (w .fst)
            searched = n , χ , vs , w₀ , (from , sym (cong (λ q → (q .fst) .fst)
              (isPropLeastOf wL isSetSL sheafSL P
                (search n χ vs w₀ , search-least n χ vs w₀) (wS , (sat , min)))))

          table : ∥ Searched Z (w .fst) ∥♯[ ℓ ]
          table = ∣ AtTable.searched
            (p .snd ∙ cong (λ p → p .fst) (valOf-same s (p .fst) (suc n) χ qs)) ∣♯
            where
            p : Σ[ m ∶ s .fst ∈ᵗ (AllCodes A) .fst ] (T .fst ≡ (SM.valOf s m) .fst)
            p = SM.pairs-out s T (Rd.b-tab h)

        code : ∥ Searched Z (w .fst) ∥♯[ ℓ ]
        code = bind♯ (KeyIn.keyIn-out i3 i4 (Env T e' e s k w Z) n qk (Rd.b-key h) .snd)
          (λ { (c , qc) → bind♯
            (freeCode-out (suc n) c (subst (λ u → u ∈ᵗ C₀ .fst) qc s∈))
            (λ { (χ , ec) → AtCode.table χ
                   (qc ∙ cong (pr (# (suc n))) ec ∙ sym (keyOf-fst (suc n) χ)) }) })

      searched : ∥ Searched Z (w .fst) ∥♯[ ℓ ]
      searched = bind♯ (ω-num k (Rd.b-num h)) (λ { (n , qk) → AtNum.code n qk })
```

```agda
    Bnd : CS.S → CS.S
    Bnd Z = cupʟ Z A

    bnd-Z : (Z z : CS.S) → z .fst ∈ᵗ Z .fst → z .fst ∈ᵗ (Bnd Z) .fst
    bnd-Z Z z = cupʟ-inl Z A (z .fst)

    bnd-L : (Z z : CS.S) → z .fst ∈ᵗ Lset lam → z .fst ∈ᵗ (Bnd Z) .fst
    bnd-L Z z = cupʟ-inr Z A (z .fst)

    Body : CS.S → CS.S → Type (ℓ-suc ℓ)
    Body Z w = (w .fst ∈ᵗ Z .fst) ⊎ ((w .fst ≡ ∅) ⊎ ⟨ (w ∷ Z ∷ []) ⊨ witFo ⟩♯)

    wit-L : (Z w : CS.S) → ⟨ (w ∷ Z ∷ []) ⊨ witFo ⟩♯ → w .fst ∈ᵗ Lset lam
    wit-L Z w hw = rec♯ ((w .fst ∈ Lset lam) .fst) ((w .fst ∈ Lset lam) .snd)
      (λ { (T , e' , e , s , k , h) → BodyRd.b-stage T e' e s k w Z h })
      (witFo-out w Z hw)
```

```agda
    opaque
      sepFo : CS.S → Formula CS.S 1
      sepFo Z = (var i0 ∈̇ con Z)
              ∨̇ ( (var i0 ≐ con ∅ʟ)
                ∨̇ ∃̇ ( (var i0 ≐ con Z) ∧̇ renameFo ρs witFo ) )

      private
        rs : (Z'' w : CS.S)
           → ⟨ (Z'' ∷ w ∷ []) ⊨ renameFo ρs witFo ⟩♯ ≡ ⟨ (w ∷ Z'' ∷ []) ⊨ witFo ⟩♯
        rs Z'' w = cong ⟨_⟩♯ (Ren.⊨-rename ρs witFo (Z'' ∷ w ∷ []) (w ∷ Z'' ∷ []) (ags Z'' w))

      sep-out : (Z w : CS.S) → ⟨ (w ∷ []) ⊨ sepFo Z ⟩♯ → ∥ Body Z w ∥♯[ ℓ ]
      sep-out Z w h = bind♯ h (λ
        { (inl hz) → ∣ inl hz ∣♯
        ; (inr h') → bind♯ h' (λ
          { (inl e) → ∣ inr (inl e) ∣♯
          ; (inr hw) → map♯ (λ { (Z'' , (eZ , hr)) → inr (inr
              (subst (λ u → ⟨ (w ∷ u ∷ []) ⊨ witFo ⟩♯) (L≡ {x = Z''} {y = Z} eZ)
                (transport (rs Z'' w) hr))) }) hw }) })

      sep-in : (Z w : CS.S) → Body Z w → ⟨ (w ∷ []) ⊨ sepFo Z ⟩♯
      sep-in Z w (inl hz) = ∣ inl hz ∣♯
      sep-in Z w (inr (inl e)) = ∣ inr ∣ inl e ∣♯ ∣♯
      sep-in Z w (inr (inr hw)) = ∣ inr ∣ inr ∣ Z , (refl , transport (sym (rs Z w)) hw) ∣♯ ∣♯ ∣♯

    opaque
      Φ : CS.S → CS.S
      Φ Z = hasSeparationL (Bnd Z) (sepFo Z) .fst .fst

      Φ-mem : (Z w : CS.S) → (w CS.∈ˢ Φ Z) ≡ ((w CS.∈ˢ Bnd Z) ∧̃ ((w ∷ []) ⊨ sepFo Z))
      Φ-mem Z = hasSeparationL (Bnd Z) (sepFo Z) .fst .snd

    Φ-in : (Z w : CS.S) → Body Z w → w .fst ∈ᵗ (Φ Z) .fst
    Φ-in Z w b = subst ⟨_⟩♯ (sym (Φ-mem Z w)) (bnd b , sep-in Z w b)
      where
      bnd : Body Z w → w .fst ∈ᵗ (Bnd Z) .fst
      bnd (inl hz) = bnd-Z Z w hz
      bnd (inr (inl e)) = bnd-L Z w (subst (λ u → u ∈ᵗ Lset lam) (sym e) HSH.∅∈Lsetα)
      bnd (inr (inr hw)) = bnd-L Z w (wit-L Z w hw)

    Φ-out : (Z w : CS.S) → w .fst ∈ᵗ (Φ Z) .fst → ∥ Body Z w ∥♯[ ℓ ]
    Φ-out Z w h = sep-out Z w (subst ⟨_⟩♯ (Φ-mem Z w) h .snd)
```

```agda
    opaque
      bodyF : Formula CS.S 3
      bodyF = (var i0 ∈̇ var i2) ∨̇ ((var i0 ≐ con ∅ʟ) ∨̇ renameFo ρf witFo)

      ΦFo : Formula CS.S 2
      ΦFo = ∀̇ ( ((var i0 ∈̇ var i1) ⇒̇ bodyF) ∧̇ (bodyF ⇒̇ (var i0 ∈̇ var i1)) )

      private
        rf : (w Z' Z : CS.S)
           → ⟨ (w ∷ Z' ∷ Z ∷ []) ⊨ renameFo ρf witFo ⟩♯ ≡ ⟨ (w ∷ Z ∷ []) ⊨ witFo ⟩♯
        rf w Z' Z = cong ⟨_⟩♯ (Ren.⊨-rename ρf witFo (w ∷ Z' ∷ Z ∷ []) (w ∷ Z ∷ []) (agf w Z' Z))

      bodyF-out : (w Z' Z : CS.S) → ⟨ (w ∷ Z' ∷ Z ∷ []) ⊨ bodyF ⟩♯ → ∥ Body Z w ∥♯[ ℓ ]
      bodyF-out w Z' Z h = bind♯ h (λ
        { (inl hz) → ∣ inl hz ∣♯
        ; (inr h') → map♯ (λ
          { (inl e) → inr (inl e)
          ; (inr hw) → inr (inr (transport (rf w Z' Z) hw)) }) h' })

      bodyF-in : (w Z' Z : CS.S) → Body Z w → ⟨ (w ∷ Z' ∷ Z ∷ []) ⊨ bodyF ⟩♯
      bodyF-in w Z' Z (inl hz) = ∣ inl hz ∣♯
      bodyF-in w Z' Z (inr (inl e)) = ∣ inr ∣ inl e ∣♯ ∣♯
      bodyF-in w Z' Z (inr (inr hw)) = ∣ inr ∣ inr (transport (sym (rf w Z' Z)) hw) ∣♯ ∣♯

      Φ-defines : (Z : CS.S) → ⟨ (Φ Z ∷ Z ∷ []) ⊨ ΦFo ⟩♯
      Φ-defines Z w =
          (λ h → rec♯ (((w ∷ Φ Z ∷ Z ∷ []) ⊨ bodyF) .fst) (((w ∷ Φ Z ∷ Z ∷ []) ⊨ bodyF) .snd)
                   (bodyF-in w (Φ Z) Z) (Φ-out Z w h))
        , (λ h → rec♯ ((w .fst ∈ (Φ Z) .fst) .fst) ((w .fst ∈ (Φ Z) .fst) .snd)
                   (Φ-in Z w) (bodyF-out w (Φ Z) Z h))

      Φ-only : (Z Z' : CS.S) → ⟨ (Z' ∷ Z ∷ []) ⊨ ΦFo ⟩♯ → Z' ≡ Φ Z
      Φ-only Z Z' h = extensionalL (λ v → hProp♯≡ (fwd v) (bwd v))
        where
        fwd : (v : CS.S) → v .fst ∈ᵗ Z' .fst → v .fst ∈ᵗ (Φ Z) .fst
        fwd v hv = rec♯ ((v .fst ∈ (Φ Z) .fst) .fst) ((v .fst ∈ (Φ Z) .fst) .snd)
          (Φ-in Z v) (bodyF-out v Z' Z (h v .fst hv))

        bwd : (v : CS.S) → v .fst ∈ᵗ (Φ Z) .fst → v .fst ∈ᵗ Z' .fst
        bwd v hv = h v .snd
          (rec♯ (((v ∷ Z' ∷ Z ∷ []) ⊨ bodyF) .fst) (((v ∷ Z' ∷ Z ∷ []) ⊨ bodyF) .snd)
            (bodyF-in v Z' Z) (Φ-out Z v hv))
```

```agda
    out-at : (Z : CS.S) → ((z : S) → z ∈ᵗ Z .fst → z ∈ᵗ Lset lam)
           → (z : S) (hz : z ∈ᵗ (Φ Z) .fst) → ∥ Reads Z z ∥♯[ ℓ ]
    out-at Z Z⊆ z hz = bind♯ (Φ-out Z zS hz) cases
      where
      zS : CS.S
      zS = z , isL-trans {x = (Φ Z) .fst} {y = z} hz ((Φ Z) .snd)

      viaWit : Σ[ T ∶ CS.S ] Σ[ e' ∶ CS.S ] Σ[ e ∶ CS.S ] Σ[ s ∶ CS.S ] Σ[ k ∶ CS.S ]
                 ⟨ Env T e' e s k zS Z ⊨ bodyFo ⟩♯
             → ∥ Reads Z z ∥♯[ ℓ ]
      viaWit (T , e' , e , s , k , hb) =
        map♯ (λ sr → inr (inr sr)) (Out.searched Z Z⊆ zS T e' e s k hb)

      cases : Body Z zS → ∥ Reads Z z ∥♯[ ℓ ]
      cases (inl h') = ∣ inl h' ∣♯
      cases (inr (inl e)) = ∣ inr (inl e) ∣♯
      cases (inr (inr hw)) = bind♯ (witFo-out zS Z hw) viaWit

    pack : StepPack
    pack = record
      { Φ       = Φ
      ; ΦFo     = ΦFo
      ; defines = Φ-defines
      ; only    = Φ-only
      ; grows   = λ Z z hz → Φ-in Z (z , isL-trans {x = Z .fst} {y = z} hz (Z .snd)) (inl hz)
      ; junk    = λ Z → Φ-in Z ∅ʟ (inr (inl refl))
      ; least   = λ Z k χ vs from w₀ →
                    Φ-in Z (Least.aS Z k χ vs from w₀) (inr (inr (Least.least Z k χ vs from w₀)))
      ; out     = out-at
      }
```

</div>
</details>

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Discharge (lam : S) (ordλ : IsOrd lam)
  (succλ : (d : S) → d ∈ᵗ lam → sucV d ∈ᵗ lam)
  (X : S) (X⊆L : (x : S) → x ∈ᵗ X → x ∈ᵗ Lset lam)
  (∅∈λ : ∅ ∈ᵗ lam)
  (M-isL : ⟨ isL (HullStage.M lam ordλ succλ X X⊆L ∅∈λ) ⟩) where
```
</summary>
<div class="submodule-fold-content">

```agda
  module HS = HullStage lam ordλ succλ X X⊆L ∅∈λ using ( M )
  module HSC = HullStage.C lam ordλ succλ X X⊆L ∅∈λ using ( πX )
  module P = PiIn (HS.M , M-isL) using ( πX-isL )

  pixL : (x : S) → x ∈ᵗ HSC.πX → ⟨ isL x ⟩
  pixL = P.πX-isL
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Condense′ (lam : S) (ordλ : IsOrd lam)
  (succλ : (d : S) → d ∈ᵗ lam → sucV d ∈ᵗ lam)
  (X : S) (X⊆L : (x : S) → x ∈ᵗ X → x ∈ᵗ Lset lam)
  (∅∈λ : ∅ ∈ᵗ lam)
  (elem : Frame.A.Elementary lam ordλ succλ X X⊆L ∅∈λ)
  (sup : Superadequate lam)
  (X-isL : ⟨ isL X ⟩)
  where
```
</summary>
<div class="submodule-fold-content">

```agda
  module T = Telescope lam ordλ succλ X X⊆L ∅∈λ using ( Code; val; Reads; module StepPack )
  module TB = Telescope.Build lam ordλ succλ X X⊆L ∅∈λ using ( pack; Φ )
  module HI = Telescope.HullIter lam ordλ succλ X X⊆L ∅∈λ X-isL TB.pack
    using ( hullL; hullL-spec; hullStep; hullStep-suc; hullStep-in; hullStep⊆Hull; depth; M-isL )
  module HS = HullStage lam ordλ succλ X X⊆L ∅∈λ using ( M )
  module HSH = HullStage.H lam ordλ succλ X X⊆L ∅∈λ using ( Hull⊆L )
  module HSC = HullStage.C lam ordλ succλ X X⊆L ∅∈λ using ( πX )
  module D = Discharge lam ordλ succλ X X⊆L ∅∈λ HI.M-isL using ( pixL )

  hullL : CS.S
  hullL = HI.hullL

  hullL-spec : hullL .fst ≡ HS.M
  hullL-spec = HI.hullL-spec

  hullStep : ℕ → CS.S
  hullStep = HI.hullStep

  hullStep-suc : (n : ℕ) → hullStep (suc n) ≡ TB.Φ (hullStep n)
  hullStep-suc = HI.hullStep-suc

  hullStep-in : (c : T.Code) → (T.val c) .fst ∈ᵗ (hullStep (HI.depth c)) .fst
  hullStep-in = HI.hullStep-in

  hullStep⊆Hull : (n : ℕ) (z : S) → z ∈ᵗ (hullStep n) .fst → z ∈ᵗ HS.M
  hullStep⊆Hull = HI.hullStep⊆Hull

  M-isL : ⟨ isL HS.M ⟩
  M-isL = HI.M-isL

  pixL : (x : S) → x ∈ᵗ HSC.πX → ⟨ isL x ⟩
  pixL = D.pixL

  condenses′ : Σ[ β ∶ S ] (IsOrd β × (HSC.πX ≡ Lset β))
  condenses′ = Condense.condenses lam ordλ succλ X X⊆L ∅∈λ elem sup D.pixL
```

</div>
</details>

