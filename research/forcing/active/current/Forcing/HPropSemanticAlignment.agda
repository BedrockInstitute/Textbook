{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.HPropSemanticAlignment {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Term; Formula; con; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import Compatibility.TruthAlgebra using ( hPropAlgebra )
import FOL.Semantics
import Compatibility.AlgebraStructure
import Compatibility.AlgebraSemantics

open hPropView 𝒮

structure : Compatibility.AlgebraStructure.ZFStructure (hPropAlgebra ℓ)
structure = record { S = S; isSetS = isSetS; _≈ˢ_ = _≈ˢ_; _∈ˢ_ = _∈ˢ_ }

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  private module Current = FOL.Semantics.At 𝒮 K ι using ( _⊨_; ⟦_⟧ )
  private module Historical = Compatibility.AlgebraSemantics.At (hPropAlgebra ℓ) structure K ι using ( _⊨_; ⟦_⟧ )

  term-agreement : ∀ {n} (t : Term K n) (γ : Vec S n) → Historical.⟦ t ⟧ γ ≡ Current.⟦ t ⟧ γ
  term-agreement (con c) γ = refl
  term-agreement (var i) γ = refl

  agreement : ∀ {n} (φ : Formula K n) (γ : Vec S n) → Historical._⊨_ γ φ ≡ Current._⊨_ γ φ
  agreement (t ∈̇ u) γ = cong₂ _∈ˢ_ (term-agreement t γ) (term-agreement u γ)
  agreement (t ≐ u) γ = cong₂ _≈ˢ_ (term-agreement t γ) (term-agreement u γ)
  agreement (φ ∧̇ ψ) γ = cong₂ _⊓_ (agreement φ γ) (agreement ψ γ)
  agreement (φ ∨̇ ψ) γ = cong₂ _⊔_ (agreement φ γ) (agreement ψ γ)
  agreement (φ ⇒̇ ψ) γ = cong₂ _⇒_ (agreement φ γ) (agreement ψ γ)
  agreement ⊥̇ γ = refl
  agreement (∃̇ φ) γ = cong (λ F → ∃[ x ∶ S ] F x) (funExt (λ x → agreement φ (x ∷ γ)))
  agreement (∀̇ φ) γ = cong (λ F → ∀[ x ∶ S ] F x) (funExt (λ x → agreement φ (x ∷ γ)))
  agreement (∀̇∈ t φ) γ = cong (λ F → ∀[ x ∶ S ] F x)
    (funExt (λ x → cong₂ _⇒_ (cong (x ∈ˢ_) (term-agreement t γ)) (agreement φ (x ∷ γ))))
  agreement (∃̇∈ t φ) γ = cong (λ F → ∃[ x ∶ S ] F x)
    (funExt (λ x → cong₂ _⊓_ (cong (x ∈ˢ_) (term-agreement t γ)) (agreement φ (x ∷ γ))))
