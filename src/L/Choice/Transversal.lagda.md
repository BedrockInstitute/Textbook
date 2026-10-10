```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Choice by a transversal
<!--zh-->
# 以横截集实现选择
<!--ja-->
# 横断集合による選択
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )
```

<!--en-->
This chapter proves the axiom of choice for the constructible universe in the transversal form that its model requires: for a set whose members are nonempty and pairwise disjoint, there is a set meeting each member in exactly one element (`transversal`{.Agda}). The set is obtained by separating, inside a bounding stage, the least element of each member under the canonical well-ordering. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `nr`{.Agda}, an instance of null resizing, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章以横截集的形式证明可构造宇宙的选择公理，这正是其模型所要求的形式：对于元素均非空且两两不交的集合，存在一个与每个元素恰交于一点的集合 (`transversal`{.Agda})。该集合由分离得到：在上界[层]{.term-ref #stage}内，取每个元素按典范良序的最小元素。本章以宇宙等级 `ℓ`{.Agda}、零化命题降级 `nr`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は、構成可能宇宙の選択公理を、そのモデルが要求する横断集合の形で証明する。各要素が空でなく互いに素である集合に対し、各要素とちょうど一点で交わる集合が存在する (`transversal`{.Agda})。この集合は、上界となる段階の中で、各要素の正準整列順序に関する最小要素を分出して得られる。本章は宇宙レベル `ℓ`{.Agda}、零化命題リサイズ `nr`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.Choice.Transversal {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( Ω♯⁺; ⟨_⟩♯; null⊥; isSheaf; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; isSheafΣnull )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _∧̇_; ¬̇_; ∃̇_ )
import FOL.ZFModel
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; sep; trunc; 𝒮ᵥ; isSheafV♯; ∈-small )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫≃ )
open import V.Coding {ℓ} Ω♯r using ( pr )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; isL; isL-trans; IsOrd; Lset; Lset→isL )
open import L.Axioms.Basic {ℓ} Ω♯r using ( LsetS )
open import L.Choice.FirstIntersectionStage {ℓ} Ω♯r using ( bound-below₂ )
open import L.Choice.StageOrders {ℓ} Ω♯r using ( Mem; relOf )
open import L.Choice.InternalWellOrder {ℓ} nr Ω♯r using ( module Bound )
open import L.Coding.Model {ℓ} Ω♯r using ( appC; appC-adequate )
open import L.WellOrder.Base {ℓ} using ( SWO♯; IsLeast; isPropLeastOf; extractLeast )
open import L.Choice.FiniteStageOrders {ℓ} Ω♯r using ( leastExistsˢ )
```

```agda
open ZFStructure 𝒮ʟ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

module ModelL = FOL.ZFModel 𝒮ʟ
open ModelL using ( isZFModel )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
opaque
  Pick : S → S → Formula S 1
  Pick c r =
    ∃̇ ( (var zero ∈̇ con c)
      ∧̇ ( (var (suc zero) ∈̇ var zero)
        ∧̇ (¬̇ ∃̇ ( (var zero ∈̇ var (suc zero)) ∧̇ appC r zero (suc (suc zero)) )) ) )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Trans (zf : isZFModel) (a : S)
             (inh : (x : S) → ⟨ x ∈ˢ a ⟩♯ → ∥ Σ[ y ∶ S ] ⟨ y ∈ˢ x ⟩♯ ∥♯[ ℓ ])
             (disj : (x y : S) → ⟨ x ∈ˢ a ⟩♯ → ⟨ y ∈ˢ a ⟩♯
                   → ∥ Σ[ z ∶ S ] (⟨ z ∈ˢ x ⟩♯ × ⟨ z ∈ˢ y ⟩♯) ∥♯[ ℓ ] → x ≡ y) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open ModelL.isZFModel zf using ( separate; separate-spec; _∩_; ∩-spec )
  private module B = Bound (a .fst) (a .snd)

  β : V♯
  β = B.boundOrd

  oβ : IsOrd β
  oβ = B.boundOrd-ord

  W : SWO♯ (Mem (Lset β))
  W = B.boundOrder

  rel : S
  rel = B.orderL

  elt : Mem (Lset β) → S
  elt m = m .fst , Lset→isL β oβ (m .fst) (m .snd)

  Cell : S → Mem (Lset β) → Ω♯⁺ ℓ
  Cell x m = m .fst ∈ x .fst

  private
    setMem : isSet (Mem (Lset β))
    setMem = isSetΣ trunc (λ x → isProp→isSet ((x ∈ Lset β) .fst .snd))

    sheafMem : isSheaf ℓ (Mem (Lset β))
    sheafMem = isSheafΣnull isSheafV♯ (λ x → (x ∈ Lset β) .fst) (λ x → (x ∈ Lset β) .snd)

  Least′ : S → S → Type (ℓ-suc ℓ)
  Least′ x z = Σ[ h ∶ z .fst ∈ᵗ Lset β ] IsLeast W (Cell x) (z .fst , h)

  private
    members : (x : S) → ⟨ x ∈ˢ a ⟩♯ → ∥ Σ[ m ∶ Mem (Lset β) ] ⟨ Cell x m ⟩♯ ∥♯[ ℓ ]
    members x x∈a = map♯ atMember (inh x x∈a)
      where
      atMember : Σ[ y ∶ S ] ⟨ y ∈ˢ x ⟩♯ → Σ[ m ∶ Mem (Lset β) ] ⟨ Cell x m ⟩♯
      atMember (y , y∈x) = (y .fst , bound-below₂ (a .fst) (a .snd) (x .fst) (y .fst) y∈x x∈a) , y∈x

    Predecessor : S → S → S → Type (ℓ-suc ℓ)
    Predecessor x z w = ⟨ w ∈ˢ x ⟩♯ × ⟨ (w ∷ x ∷ z ∷ []) ⊨ appC rel zero (suc (suc zero)) ⟩♯

    Out : S → Type (ℓ-suc ℓ)
    Out z = ∥ Σ[ x ∶ S ] (⟨ x ∈ˢ a ⟩♯ × Least′ x z) ∥♯[ ℓ ]

  opaque
    least : (x : S) → ⟨ x ∈ˢ a ⟩♯ → Σ[ m ∶ Mem (Lset β) ] IsLeast W (Cell x) m
    least x x∈a = extractLeast W setMem sheafMem (Cell x)
      (leastExistsˢ W ⟪ Lset β ⟫≃ (Cell x) (λ m → ∈-small (m .fst) (x .fst)) (members x x∈a))

  opaque
    unfolding Pick

    pick-in : (x : S) → ⟨ x ∈ˢ a ⟩♯ → (z : S) → Least′ x z → ⟨ (z ∷ []) ⊨ Pick a rel ⟩♯
    pick-in x x∈a z (hz , (z∈x , mini)) = ∣ x , (x∈a , (z∈x , neg)) ∣♯
      where
      noPredecessor : Σ[ w ∶ S ] Predecessor x z w → ⊥₀
      noPredecessor (w , (w∈x , hap)) = mini (w .fst , hw) w∈x lt
        where
        hw : w .fst ∈ᵗ Lset β
        hw = bound-below₂ (a .fst) (a .snd) (x .fst) (w .fst) w∈x x∈a
        hpr : pr (w .fst) (z .fst) ∈ᵗ rel .fst
        hpr = subst ⟨_⟩♯ (appC-adequate rel zero (suc (suc zero)) (w ∷ x ∷ z ∷ [])) hap
        lt : relOf W (w .fst , hw) (z .fst , hz)
        lt = B.orderL-rep (w .fst , hw) (z .fst , hz) hpr

      neg : ∥ Σ[ w ∶ S ] Predecessor x z w ∥♯[ ℓ ] → Lift {j = ℓ-suc ℓ} ⊥₀
      neg q = lift (rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ) (λ t → lift (noPredecessor t)) q .lower)

    pick-out : (z : S) → ⟨ (z ∷ []) ⊨ Pick a rel ⟩♯ → Out z
    pick-out z = map♯ atTwo
      where
      atTwo : Σ[ x ∶ S ] (⟨ x ∈ˢ a ⟩♯ × (⟨ z ∈ˢ x ⟩♯ × (∥ Σ[ w ∶ S ] Predecessor x z w ∥♯[ ℓ ] → Lift {j = ℓ-suc ℓ} ⊥₀)))
            → Σ[ x ∶ S ] (⟨ x ∈ˢ a ⟩♯ × Least′ x z)
      atTwo (x , (x∈a , (z∈x , neg))) = x , (x∈a , (hz , (z∈x , mini)))
        where
        hz : z .fst ∈ᵗ Lset β
        hz = bound-below₂ (a .fst) (a .snd) (x .fst) (z .fst) z∈x x∈a
        mini : (b : Mem (Lset β)) → ⟨ Cell x b ⟩♯ → relOf W b (z .fst , hz) → ⊥₀
        mini b b∈x lt = lower (neg ∣ elt b , (b∈x , hap) ∣♯)
          where
          hpr : pr (b .fst) (z .fst) ∈ᵗ rel .fst
          hpr = B.orderL-fill b (z .fst , hz) lt
          hap : ⟨ (elt b ∷ x ∷ z ∷ []) ⊨ appC rel zero (suc (suc zero)) ⟩♯
          hap = subst ⟨_⟩♯ (sym (appC-adequate rel zero (suc (suc zero)) (elt b ∷ x ∷ z ∷ []))) hpr

  transversalSet : S
  transversalSet = separate (LsetS β oβ) (Pick a rel)

  private
    inC : (z : S) → z .fst ∈ᵗ Lset β → ⟨ (z ∷ []) ⊨ Pick a rel ⟩♯ → ⟨ z ∈ˢ transversalSet ⟩♯
    inC z hL hp = subst ⟨_⟩♯ (sym (separate-spec (LsetS β oβ) (Pick a rel) z)) (hL , hp)

    outC : (z : S) → ⟨ z ∈ˢ transversalSet ⟩♯ → ⟨ (z ∷ []) ⊨ Pick a rel ⟩♯
    outC z h = (subst ⟨_⟩♯ (separate-spec (LsetS β oβ) (Pick a rel) z) h) .snd
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Cut (x : S) (x∈a : ⟨ x ∈ˢ a ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

```agda
    private
      m : Mem (Lset β)
      m = least x x∈a .fst

      lm : IsLeast W (Cell x) m
      lm = least x x∈a .snd

      z₀ : S
      z₀ = elt m

      inMeet : (z : S) → ⟨ z ∈ˢ transversalSet ⟩♯ → ⟨ z ∈ˢ x ⟩♯ → ⟨ z ∈ˢ (transversalSet ∩ x) ⟩♯
      inMeet z hc hx = subst ⟨_⟩♯ (sym (∩-spec transversalSet x z)) (hc , hx)

      outMeet : (z : S) → ⟨ z ∈ˢ (transversalSet ∩ x) ⟩♯ → ⟨ z ∈ˢ transversalSet ⟩♯ × ⟨ z ∈ˢ x ⟩♯
      outMeet z h = subst ⟨_⟩♯ (∩-spec transversalSet x z) h

      centre : Σ[ z ∶ S ] ⟨ z ∈ˢ (transversalSet ∩ x) ⟩♯
      centre = z₀ , inMeet z₀ (inC z₀ (m .snd) (pick-in x x∈a z₀ (m .snd , lm))) (lm .fst)

      same : (z : S) → ⟨ z ∈ˢ (transversalSet ∩ x) ⟩♯ → z .fst ≡ m .fst
      same z h = rec♯ ((z .fst ≡ m .fst) , trunc (z .fst) (m .fst)) (λ P d f → sep P d (z .fst) (m .fst) f)
        atOut (pick-out z (outC z ((outMeet z h) .fst)))
        where
        z∈x : ⟨ z ∈ˢ x ⟩♯
        z∈x = (outMeet z h) .snd
        atOut : Σ[ x' ∶ S ] (⟨ x' ∈ˢ a ⟩♯ × Least′ x' z) → z .fst ≡ m .fst
        atOut (x' , (x'∈a , (hz , lz))) =
          cong (λ p → (p .fst) .fst) (isPropLeastOf W setMem sheafMem (Cell x) ((z .fst , hz) , lz') (m , lm))
          where
          x≡x' : x ≡ x'
          x≡x' = disj x x' x∈a x'∈a ∣ z , (z∈x , lz .fst) ∣♯
          lz' : IsLeast W (Cell x) (z .fst , hz)
          lz' = subst (λ y → IsLeast W (Cell y) (z .fst , hz)) (sym x≡x') lz

    meetsOnce : isContr (Σ[ z ∶ S ] ⟨ z ∈ˢ (transversalSet ∩ x) ⟩♯)
    meetsOnce = centre , atPoint
      where
      atPoint : (p : Σ[ z ∶ S ] ⟨ z ∈ˢ (transversalSet ∩ x) ⟩♯) → centre ≡ p
      atPoint (z , h) = sym (Σ≡Prop (λ w → (w ∈ˢ (transversalSet ∩ x)) .fst .snd)
                                     (Σ≡Prop (λ v → (isL v) .snd) (same z h)))
```

</div>
</details>

```agda
  transversal : (x : S) → ⟨ x ∈ˢ a ⟩♯ → isContr (Σ[ z ∶ S ] ⟨ z ∈ˢ (transversalSet ∩ x) ⟩♯)
  transversal = Cut.meetsOnce
```

</div>
</details>

```agda
ChoiceStatement : isZFModel → Type (ℓ-suc ℓ)
ChoiceStatement zf =
  (a : S)
  → ((x : S) → ⟨ x ∈ˢ a ⟩♯ → ∥ Σ[ y ∶ S ] ⟨ y ∈ˢ x ⟩♯ ∥♯[ ℓ ])
  → ((x y : S) → ⟨ x ∈ˢ a ⟩♯ → ⟨ y ∈ˢ a ⟩♯ → ∥ Σ[ z ∶ S ] (⟨ z ∈ˢ x ⟩♯ × ⟨ z ∈ˢ y ⟩♯) ∥♯[ ℓ ] → x ≡ y)
  → ∥ Σ[ c ∶ S ] ((x : S) → ⟨ x ∈ˢ a ⟩♯ → isContr (Σ[ z ∶ S ] ⟨ z ∈ˢ (c ∩ x) ⟩♯)) ∥♯[ ℓ ]
  where open ModelL.isZFModel zf using ( _∩_ )

hasChoiceL : (zf : isZFModel) → ChoiceStatement zf
hasChoiceL zf a inh disj = ∣ T.transversalSet , T.transversal ∣♯
  where module T = Trans zf a inh disj
```
