```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Internalizing recursive definitions in L
<!--zh-->
# L 中递归定义的内部化
<!--ja-->
# L における再帰的定義の内部化
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing; ΩResizing→Resizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.Recursion {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; null∧; Ω♯; ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; isSheaf; glueSheaf; glueSheaf-β
        ; sepSheaf; module Connectives )
open import Base.InternalClassical using ( module Classical )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula )
import FOL.Absoluteness
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ; isSheafV♯ )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; nullIsL; isL-trans; IsOrd; Lset-mono )
open import L.Ordinal {ℓ} Ωr using ( boundingOrd )
open import L.Stage {ℓ} Ωr using ( stage; stage-ord; stage-mem )
open import L.Axioms.Basic {ℓ} Ωr using ( LsetS )
open import L.Axioms.Full {ℓ} Ωr using ( hasReplacementL )
open ZFStructure 𝒮ʟ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
open Classical (ΩResizing→Resizing Ωr) using ( extract )

module ModelL = FOL.ZFModel 𝒮ʟ
open ModelL using ( SetOf )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
open import Cubical.Foundations.Isomorphism using ( isoToIsEquiv )
```

## What a recursion has to supply

```agda
record Recursion : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    dom   : S
    graph : Formula S 2
    funct : (x : S) → ⟨ x ∈ˢ dom ⟩♯ → isContr (Σ[ y ∶ S ] ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯)

smallDom : (X : Type ℓ) (f : X → S) → Σ[ d ∶ S ] ((x : X) → ⟨ f x ∈ˢ d ⟩♯)
smallDom X f = LsetS β oβ , mem
  where
  b : Σ[ β ∶ V♯ ] (IsOrd β × ((x : X) → stage ((f x) .fst) (f x .snd) ∈ᵗ β))
  b = boundingOrd X (λ x → stage ((f x) .fst) (f x .snd))
        (λ x → stage-ord ((f x) .fst) (f x .snd))
  β : V♯
  β = b .fst
  oβ : IsOrd β
  oβ = b .snd .fst
  mem : (x : X) → ⟨ f x ∈ˢ LsetS β oβ ⟩♯
  mem x = Lset-mono {α = β} {β = stage ((f x) .fst) (f x .snd)} (b .snd .snd x)
            (stage-mem ((f x) .fst) (f x .snd))
```

## The value range

```agda
module Of (R : Recursion) where
  open Recursion R public

  private
    Image : S → Ω♯ ℓ
    Image y = ∃̃[ x ∶ S ] (x ∈ˢ dom) ∧̃ ((y ∷ x ∷ []) ⊨ graph)
    r : SetOf Image
    r = hasReplacementL dom graph funct .fst

  table : S
  table = r .fst

  table-mem : (y : S) → (y ∈ˢ table) ≡ Image y
  table-mem = r .snd

  table-in : (x y : S) → ⟨ x ∈ˢ dom ⟩♯ → ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯ → ⟨ y ∈ˢ table ⟩♯
  table-in x y x∈ h = subst ⟨_⟩♯ (sym (table-mem y)) ∣ x , (x∈ , h) ∣♯

  table-out : (y : S) → ⟨ y ∈ˢ table ⟩♯ → ⟨ Image y ⟩♯
  table-out y h = subst ⟨_⟩♯ (table-mem y) h

  val : (x : S) → ⟨ x ∈ˢ dom ⟩♯ → S
  val x x∈ = funct x x∈ .fst .fst

  val-uniq : (x : S) (x∈ : ⟨ x ∈ˢ dom ⟩♯) (y : S)
           → ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯ → val x x∈ ≡ y
  val-uniq x x∈ y h = cong (λ p → p .fst) (funct x x∈ .snd (y , h))
```

## From unique existence to functionality

```agda
private
  isSheafS : isSheaf ℓ S
  isSheafS P d = isoToIsEquiv (iso (λ y _ → y) g sec ret)
    where
    g : (⟨ P ⟩ → S) → S
    g k = glueSheaf isSheafV♯ P d (λ p → k p .fst)
        , nullIsL _ P d λ p →
            subst (λ w → ⟨ isL w ⟩) (sym (glueSheaf-β isSheafV♯ P d (λ p → k p .fst) p)) (k p .snd)
    sec : (k : ⟨ P ⟩ → S) → (λ _ → g k) ≡ k
    sec k = funExt λ p → Σ≡Prop (λ v → isL v .snd) (glueSheaf-β isSheafV♯ P d (λ p → k p .fst) p)
    ret : (w : S) → g (λ _ → w) ≡ w
    ret w = Σ≡Prop (λ v → isL v .snd)
      (sepSheaf isSheafV♯ P d _ _ λ p → glueSheaf-β isSheafV♯ P d (λ _ → w .fst) p)

mereFunct : (graph : Formula S 2) (x : S)
          → ∥ Σ[ y ∶ S ] (⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯
                        × ((y' : S) → ⟨ (y' ∷ x ∷ []) ⊨ graph ⟩♯ → y' ≡ y)) ∥♯[ ℓ ]
          → isContr (Σ[ y ∶ S ] ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯)
mereFunct graph x t = (u .fst , u .snd .fst)
  , λ v → Σ≡Prop (λ w → ((w ∷ x ∷ []) ⊨ graph) .fst .snd) (sym (u .snd .snd (v .fst) (v .snd)))
  where
  Sat : S → hProp (ℓ-suc ℓ)
  Sat y = ((y ∷ x ∷ []) ⊨ graph) .fst
  Uniq : S → hProp (ℓ-suc ℓ)
  Uniq y = ((y' : S) → ⟨ Sat y' ⟩ → y' ≡ y) , isPropΠ λ _ → isPropΠ λ _ → isSetS _ _
  φ : S → hProp (ℓ-suc ℓ)
  φ y = Sat y ∧ Uniq y
  nφ : (y : S) → isNull ℓ (φ y)
  nφ y = null∧ ℓ (Sat y) (Uniq y) (((y ∷ x ∷ []) ⊨ graph) .snd)
    λ P d f y' s → sepSheaf isSheafS P d y' y λ p → f p y' s
  unique : (y y' : S) → ⟨ φ y ⟩ → ⟨ φ y' ⟩ → y ≡ y'
  unique y y' h h' = sym (h .snd y' (h' .fst))
  u : Σ[ y ∶ S ] ⟨ φ y ⟩
  u = extract isSheafS φ nφ unique t
```

## Starting from a metatheoretic function

```agda
record Definition : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    dom     : S
    fn      : S → S
    graph   : Formula S 2
    defines : (x : S) → ⟨ x ∈ˢ dom ⟩♯ → ⟨ (fn x ∷ x ∷ []) ⊨ graph ⟩♯
    only    : (x : S) → ⟨ x ∈ˢ dom ⟩♯ → (y : S)
            → ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯ → y ≡ fn x

asRecursion : Definition → Recursion
asRecursion D = record
  { dom   = D.dom
  ; graph = D.graph
  ; funct = λ x x∈ → (D.fn x , D.defines x x∈)
          , λ v → Σ≡Prop (λ w → ((w ∷ x ∷ []) ⊨ D.graph) .fst .snd)
                         (sym (D.only x x∈ (v .fst) (v .snd))) }
  where module D = Definition D
```

## The image of a definable function

```agda
module Image (D : Definition) where
  open Definition D public
  private module R = Of (asRecursion D)

  table : S
  table = R.table
```
