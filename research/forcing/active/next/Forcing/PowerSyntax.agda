{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.PowerSyntax {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_; ∀̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.AxiomSyntax using ( iff )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Power : S → S → Ω♯ (ℓ-suc ℓ)
Power P A = ∀̃[ X ∶ S ] (((X ∈ˢ P) ⇒̃ (X ⊆ˢ A)) ∧̃ ((X ⊆ˢ A) ⇒̃ (X ∈ˢ P)))

powerAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Formula K n
powerAt P A = ∀̇ (iff (var zero ∈̇ var (suc P))
  (∀̇∈ (var zero) (var zero ∈̇ var (suc (suc A)))))

power-reading : ∀ {n} (P A : Fin n) (γ : Vec S n)
  → (γ ⊨ powerAt P A) ≡ Power (lookup P γ) (lookup A γ)
power-reading P A γ = Ω♯≡ (λ h → h) (λ h → h)

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  open At K ι using () renaming ( _⊨_ to _⊨ᵏ_ )

  power-constant-reading : ∀ {n} (P A : Fin n) (γ : Vec S n)
    → (γ ⊨ᵏ powerAt P A) ≡ Power (lookup P γ) (lookup A γ)
  power-constant-reading P A γ = Ω♯≡ (λ h → h) (λ h → h)
