{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Transitivity {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( Ω♯⁺≡; module Connectives )
open import FOL.Syntax using ( Formula; var; _∈̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
Transitive : S → Ω♯⁺ ℓ
Transitive A = ∀̃[ x ∶ S ] (x ∈ˢ A) ⇒̃ (∀̃[ y ∶ S ] (y ∈ˢ x) ⇒̃ (y ∈ˢ A))

transitiveAt : ∀ {κ} {K : Type κ} {n} → Fin n → Formula K n
transitiveAt A = ∀̇∈ (var A) (∀̇∈ (var zero) (var zero ∈̇ var (suc (suc A))))

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  open At K ι using ( _⊨_ )

  transitive-reading : ∀ {n} (A : Fin n) (γ : Vec S n)
    → (γ ⊨ transitiveAt A) ≡ Transitive (lookup A γ)
  transitive-reading A γ = Ω♯⁺≡ (λ h → h) (λ h → h)
