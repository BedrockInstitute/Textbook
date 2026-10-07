```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The power set in L
<!--zh-->
# L 中的幂集
<!--ja-->
# L における冪集合
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing; ΩResizing→Resizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.Axioms.Power {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; hProp♯≡; module Connectives )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; ∀̇∈ )
import FOL.Absoluteness
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; ∈-asFiber )
open import V.Constructions {ℓ} Ωr using ( 𝒫V; power← )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans; IsOrd; Lset; Lset-mono )
open import L.Ordinal {ℓ} Ωr using ( boundingOrd )
open import L.Stage {ℓ} Ωr using ( stage; stage-ord; stage-mem )
open import L.Axioms.Basic {ℓ} Ωr using ( LsetS )
open import L.Axioms.Full {ℓ} Ωr using ( hasSeparationL )
open ZFStructure 𝒮ʟ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
module ModelL = FOL.ZFModel 𝒮ʟ
open ModelL using ( SetOf; _⊆ˢ_ )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

## The condition, as a formula

```agda
subFo : S → Formula S 1
subFo a = ∀̇∈ (var zero) (var zero ∈̇ con a)
```

## Bounding the constructible subsets

```agda
module Bound (a : S) where
  private
    A P : V♯
    A = a .fst
    P = 𝒫V A

    rsz : (v : V♯) → Σ[ Q ∶ hProp ℓ ] (⟨ isL v ⟩ ≃ ⟨ Q ⟩)
    rsz v = ΩResizing→Resizing Ωr (isL v)

  Ix : Type ℓ
  Ix = Σ[ m ∶ ⟪ P ⟫ ] ⟨ rsz (⟪ P ⟫↪ m) .fst ⟩

  private
    unres : (i : Ix) → ⟨ isL (⟪ P ⟫↪ (i .fst)) ⟩
    unres i = invEq (rsz (⟪ P ⟫↪ (i .fst)) .snd) (i .snd)

    stg : Ix → V♯
    stg i = stage (⟪ P ⟫↪ (i .fst)) (unres i)

    b : Σ[ β ∶ V♯ ] (IsOrd β × ((i : Ix) → stg i ∈ᵗ β))
    b = boundingOrd Ix stg (λ i → stage-ord (⟪ P ⟫↪ (i .fst)) (unres i))

  β : V♯
  β = b .fst

  oβ : IsOrd β
  oβ = b .snd .fst

  below : (x : S) → ⟨ x ⊆ˢ a ⟩♯ → x .fst ∈ᵗ Lset β
  below x x⊆a = subst (_∈ᵗ Lset β) pa
      (Lset-mono {α = β} {β = stg i} (b .snd .snd i) (stage-mem _ (unres i)))
    where
    vsub : (v : V♯) → v ∈ᵗ x .fst → v ∈ᵗ A
    vsub v v∈ = x⊆a (v , isL-trans {x = x .fst} {y = v} v∈ (x .snd)) v∈
    m : ⟪ P ⟫
    m = ∈-asFiber (power← {v = A} {x = x .fst} vsub) .fst
    pa : ⟪ P ⟫↪ m ≡ x .fst
    pa = ∈-asFiber (power← {v = A} {x = x .fst} vsub) .snd
    i : Ix
    i = m , equivFun (rsz (⟪ P ⟫↪ m) .snd) (subst (λ w → ⟨ isL w ⟩) (sym pa) (x .snd))
```

## The field

```agda
hasPowerL : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))
hasPowerL a =
  subst (λ Q → isContr (SetOf Q)) Q≡
    (hasSeparationL (LsetS (Bound.β a) (Bound.oβ a)) (subFo a))
  where
  Q≡ : (λ x → (x ∈ˢ LsetS (Bound.β a) (Bound.oβ a)) ∧̃ ((x ∷ []) ⊨ subFo a))
     ≡ (λ x → x ⊆ˢ a)
  Q≡ = funExt (λ x → hProp♯≡ (λ h → h .snd) (λ x⊆a → Bound.below a x x⊆a , x⊆a))
```
