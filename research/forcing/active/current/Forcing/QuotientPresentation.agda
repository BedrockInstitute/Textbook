{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ; module hPropView )

module Forcing.QuotientPresentation {ℓ κ} (𝒮 : ZFStructureₕ ℓ)
  (Names : Type κ) (value : Names → ZFStructure.S 𝒮)
  (representative : (x : ZFStructure.S 𝒮) → ∥ Σ[ s ∶ Names ] value s ≡ x ∥₁) where

open hPropView 𝒮

with-membership : (S → S → hProp ℓ) → ZFStructureₕ ℓ
with-membership member = record
  { S = S
  ; isSetS = isSetS
  ; _≈ˢ_ = _≈ˢ_
  ; _∈ˢ_ = member
  }

module Along (member : S → S → hProp ℓ)
  (on-values : (s t : Names) → (value s ∈ˢ value t) ≡ member (value s) (value t)) where

  abstract
    agreement : (x y : S) → (x ∈ˢ y) ≡ member x y
    agreement x y = rec₁ (isSetHProp _ _)
      (λ { (s , sx) → rec₁ (isSetHProp _ _)
        (λ { (t , ty) → cong₂ _∈ˢ_ (sym sx) (sym ty)
          ∙ on-values s t ∙ cong₂ member sx ty }) (representative y) }) (representative x)

    membership-path : _∈ˢ_ ≡ member
    membership-path = funExt (λ x → funExt (agreement x))

    to-right : (P : (S → S → hProp ℓ) → hProp ℓ) → ⟨ P _∈ˢ_ ⟩ → ⟨ P member ⟩
    to-right P = subst ⟨_⟩ (cong P membership-path)

    to-left : (P : (S → S → hProp ℓ) → hProp ℓ) → ⟨ P member ⟩ → ⟨ P _∈ˢ_ ⟩
    to-left P = subst ⟨_⟩ (cong P (sym membership-path))
