{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.PowerSyntax {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; _∈̇_; ∀̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.AxiomSyntax using ( iff )

open hPropView 𝒮
open At S id using ( _⊨_ )

Power : S → S → hProp ℓ
Power P A = ∀[ X ∶ S ] (((X ∈ˢ P) ⇒ (X ⊆ˢ A)) ⊓ ((X ⊆ˢ A) ⇒ (X ∈ˢ P)))

powerAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Formula K n
powerAt P A = ∀̇ (iff (var zero ∈̇ var (suc P))
  (∀̇∈ (var zero) (var zero ∈̇ var (suc (suc A)))))

power-reading : ∀ {n} (P A : Fin n) (γ : Vec S n)
  → (γ ⊨ powerAt P A) ≡ Power (lookup P γ) (lookup A γ)
power-reading P A γ = refl

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  open At K ι using () renaming ( _⊨_ to _⊨ᵏ_ )

  power-constant-reading : ∀ {n} (P A : Fin n) (γ : Vec S n)
    → (γ ⊨ᵏ powerAt P A) ≡ Power (lookup P γ) (lookup A γ)
  power-constant-reading P A γ = refl
