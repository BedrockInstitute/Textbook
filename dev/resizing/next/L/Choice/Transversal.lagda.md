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
open import Base.Impredicativity using ( ΩResizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.Choice.Transversal {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( Ω♯; ⟨_⟩♯; null⊥; isSheaf; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; isSheafΣnull )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _∧̇_; ¬̇_; ∃̇_ )
import FOL.ZFModel
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; sep; trunc; 𝒮ᵥ; isSheafV♯ )
open import V.Coding {ℓ} Ωr using ( pr )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans; IsOrd; Lset; Lset→isL )
open import L.Axioms.Basic {ℓ} Ωr using ( LsetS )
open import L.Choice.FirstIntersectionStage {ℓ} Ωr using ( bound-below₂ )
open import L.Choice.StageOrders {ℓ} Ωr using ( Mem; relOf )
open import L.Choice.InternalWellOrder {ℓ} Ωr using ( module Bound )
open import L.Coding.Model {ℓ} Ωr using ( appC; appC-adequate )
open import L.WellOrder.Base {ℓ} using ( SWO♯; IsLeast; isPropLeastOf; module Least )
open import Cubical.Foundations.HLevels using ( isSetΣ )
open ZFStructure 𝒮ʟ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

module ModelL = FOL.ZFModel 𝒮ʟ
open ModelL using ( isZFModel )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

## The description

```agda
opaque
  Pick : S → S → Formula S 1
  Pick c r =
    ∃̇ ( (var zero ∈̇ con c)
      ∧̇ ( (var (suc zero) ∈̇ var zero)
        ∧̇ (¬̇ ∃̇ ( (var zero ∈̇ var (suc zero)) ∧̇ appC r zero (suc (suc zero)) )) ) )
```

## The transversal

```agda
module Trans (zf : isZFModel) (a : S)
             (inh : (x : S) → ⟨ x ∈ˢ a ⟩♯ → ∥ Σ[ y ∶ S ] ⟨ y ∈ˢ x ⟩♯ ∥♯[ ℓ ])
             (disj : (x y : S) → ⟨ x ∈ˢ a ⟩♯ → ⟨ y ∈ˢ a ⟩♯
                   → ∥ Σ[ z ∶ S ] (⟨ z ∈ˢ x ⟩♯ × ⟨ z ∈ˢ y ⟩♯) ∥♯[ ℓ ] → x ≡ y) where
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

  Cell : S → Mem (Lset β) → Ω♯ ℓ
  Cell x m = m .fst ∈ x .fst

  private
    setMem : isSet (Mem (Lset β))
    setMem = isSetΣ trunc (λ x → isProp→isSet ((x ∈ Lset β) .fst .snd))

    sheafMem : isSheaf ℓ (Mem (Lset β))
    sheafMem = isSheafΣnull isSheafV♯ (λ x → (x ∈ Lset β) .fst) (λ x → (x ∈ Lset β) .snd)

    module LW = Least Ωr W setMem sheafMem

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
    least x x∈a = LW.leastOf (Cell x) (members x x∈a)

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

  module Cut (x : S) (x∈a : ⟨ x ∈ˢ a ⟩♯) where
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

  transversal : (x : S) → ⟨ x ∈ˢ a ⟩♯ → isContr (Σ[ z ∶ S ] ⟨ z ∈ˢ (transversalSet ∩ x) ⟩♯)
  transversal = Cut.meetsOnce
```

## The theorem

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
