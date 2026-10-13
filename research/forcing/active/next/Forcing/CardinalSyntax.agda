{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CardinalSyntax {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∀̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinalAt )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE; cardinalLEAt )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Cardinal : S → Ω♯ (ℓ-suc ℓ)
Cardinal A = Ordinal A ∧̃ (∀̃[ α ∶ S ] (α ∈ˢ A) ⇒̃ (CardinalLE A α ⇒̃ ⊥̃))

cardinalAt : ∀ {κ} {K : Type κ} {n} → Fin n → Formula K n
cardinalAt A = ordinalAt A ∧̇ ∀̇∈ (var A) (cardinalLEAt (suc A) zero ⇒̇ ⊥̇)

cardinal-reading : ∀ {n} (A : Fin n) (γ : Vec S n)
  → (γ ⊨ cardinalAt A) ≡ Cardinal (lookup A γ)
cardinal-reading A γ = Ω♯≡ (λ h → h) (λ h → h)

SuccessorCardinal : S → S → Ω♯ (ℓ-suc ℓ)
SuccessorCardinal D A = Cardinal D ∧̃ ((A ∈ˢ D) ∧̃
  (∀̃[ B ∶ S ] (Cardinal B ∧̃ (A ∈ˢ B)) ⇒̃ ((D ≈ˢ B) ∨̄ (D ∈ˢ B))))

successorCardinalAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Formula K n
successorCardinalAt D A = cardinalAt D ∧̇ ((var A ∈̇ var D) ∧̇
  ∀̇ ((cardinalAt zero ∧̇ (var (suc A) ∈̇ var zero)) ⇒̇
    ((var (suc D) ≐ var zero) ∨̇ (var (suc D) ∈̇ var zero))))

successor-cardinal-reading : ∀ {n} (D A : Fin n) (γ : Vec S n)
  → (γ ⊨ successorCardinalAt D A) ≡ SuccessorCardinal (lookup D γ) (lookup A γ)
successor-cardinal-reading D A γ = Ω♯≡ (λ h → h) (λ h → h)

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  open At K ι using () renaming ( _⊨_ to _⊨ᵏ_ )

  cardinal-constant-reading : ∀ {n} (A : Fin n) (γ : Vec S n)
    → (γ ⊨ᵏ cardinalAt A) ≡ Cardinal (lookup A γ)
  cardinal-constant-reading A γ = Ω♯≡ (λ h → h) (λ h → h)

  successor-cardinal-constant-reading : ∀ {n} (D A : Fin n) (γ : Vec S n)
    → (γ ⊨ᵏ successorCardinalAt D A) ≡ SuccessorCardinal (lookup D γ) (lookup A γ)
  successor-cardinal-constant-reading D A γ = Ω♯≡ (λ h → h) (λ h → h)
