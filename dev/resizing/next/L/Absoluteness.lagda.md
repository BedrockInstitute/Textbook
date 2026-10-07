```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# From ambient formulas to formulas over L
<!--zh-->
# 外围公式到 L 上公式
<!--ja-->
# 周囲の論理式から L 上の論理式へ
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.Absoluteness {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import FOL.ZFStructure using ( ZFStructure; sheafTruth )
open import FOL.Syntax using ( Formula )
open import FOL.LevyHierarchy using ( Δ₀ )
open import FOL.Manipulation.ConstantBounding using ( BoundedFo; module Relabel )
open import FOL.Manipulation.Relabelling using ( ⊨-map )
import FOL.Absoluteness
import FOL.Semantics
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans )
open ZFStructure 𝒮ʟ using ( S )
```

## The bound is constructibility

```agda
module SemV = FOL.Semantics 𝒮ᵥ (sheafTruth V♯)
open SemV.At V♯ id using () renaming ( _⊨_ to _⊨v_ )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL using ( abs₀ ) renaming ( _⊨ᵐ_ to _⊨_ )

InL : V♯ → Type (ℓ-suc ℓ)
InL c = ⟨ isL c ⟩

module ToL = Relabel {K = V♯} {K' = S} {W = V♯}
  id (λ p → p .fst) InL (λ c p → c , p) (λ c p → refl)
open ToL public using ( liftFo; Δ₀-liftFo )
```

## The transfer

```agda
transferFo : ∀ {n} (φ : Formula V♯ n) (h : BoundedFo InL φ) → Δ₀ φ
           → (γ : Vec S n) → (γ ⊨ liftFo φ h) ≡ ((map (λ p → p .fst) γ) ⊨v φ)
transferFo φ h dφ γ =
    abs₀ (Δ₀-liftFo h dφ) γ
  ∙ sym (⊨-map 𝒮ᵥ (λ p → p .fst) id (liftFo φ h) (map (λ p → p .fst) γ))
  ∙ cong (λ ψ → (map (λ p → p .fst) γ) ⊨v ψ) (ToL.liftFo-correct φ h)
  ∙ ⊨-map 𝒮ᵥ id id φ (map (λ p → p .fst) γ)
```
