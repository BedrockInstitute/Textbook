{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.HartogsSyntax {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _⇒̇_; ∃̇_; ∀̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( KPair; kPairAt )
open import Forcing.Infinity 𝒮 using ( Successor; successorAt )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinalAt )
open import Forcing.WellOrder 𝒮 using ( WellOrder; subsetAt; wellOrderAt )
open import Forcing.OrderTypeSyntax 𝒮 using ( OrderType; orderTypeAt )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE; cardinalLEAt )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Code : S → S → Ω♯ (ℓ-suc ℓ)
Code A q = ∃̄[ D ∶ S ] ∃̄[ W ∶ S ] KPair q D W ∧̃ ((D ⊆ˢ A) ∧̃ WellOrder D W)

SuccessorValue : S → S → S → Ω♯ (ℓ-suc ℓ)
SuccessorValue A q t = ∃̄[ D ∶ S ] ∃̄[ W ∶ S ] ∃̄[ α ∶ S ]
  KPair q D W ∧̃ ((D ⊆ˢ A) ∧̃ (WellOrder D W ∧̃ (OrderType D W α ∧̃ Successor α t)))

Hartogs : S → S → Ω♯ (ℓ-suc ℓ)
Hartogs H A = Ordinal H ∧̃ (∀̃[ α ∶ S ] Ordinal α ⇒̃
  (((α ∈ˢ H) ⇒̃ CardinalLE α A) ∧̃ (CardinalLE α A ⇒̃ (α ∈ˢ H))))

codeAt : ∀ {n} → Fin n → Fin n → Formula S n
codeAt A q = ∃̇ (∃̇ (kPairAt (suc (suc q)) (suc zero) zero
  ∧̇ (subsetAt (suc zero) (suc (suc A)) ∧̇ wellOrderAt (suc zero) zero)))

successorValueAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
successorValueAt A q t = ∃̇ (∃̇ (∃̇
  (kPairAt (suc (suc (suc q))) (suc (suc zero)) (suc zero)
    ∧̇ (subsetAt (suc (suc zero)) (suc (suc (suc A)))
      ∧̇ (wellOrderAt (suc (suc zero)) (suc zero)
        ∧̇ (orderTypeAt (suc (suc zero)) (suc zero) zero
          ∧̇ successorAt zero (suc (suc (suc t)))))))))

hartogsAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Formula K n
hartogsAt H A = ordinalAt H ∧̇ ∀̇ (ordinalAt zero ⇒̇
  (((var zero ∈̇ var (suc H)) ⇒̇ cardinalLEAt zero (suc A))
    ∧̇ (cardinalLEAt zero (suc A) ⇒̇ (var zero ∈̇ var (suc H)))))

code-reading : ∀ {n} (A q : Fin n) (γ : Vec S n)
  → (γ ⊨ codeAt A q) ≡ Code (lookup A γ) (lookup q γ)
code-reading A q γ = Ω♯≡ (λ h → h) (λ h → h)

successor-value-reading : ∀ {n} (A q t : Fin n) (γ : Vec S n)
  → (γ ⊨ successorValueAt A q t) ≡ SuccessorValue (lookup A γ) (lookup q γ) (lookup t γ)
successor-value-reading A q t γ = Ω♯≡ (λ h → h) (λ h → h)

hartogs-reading : ∀ {n} (H A : Fin n) (γ : Vec S n)
  → (γ ⊨ hartogsAt H A) ≡ Hartogs (lookup H γ) (lookup A γ)
hartogs-reading H A γ = Ω♯≡ (λ h → h) (λ h → h)

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  open At K ι using () renaming ( _⊨_ to _⊨ᵏ_ )

  hartogs-constant-reading : ∀ {n} (H A : Fin n) (γ : Vec S n)
    → (γ ⊨ᵏ hartogsAt H A) ≡ Hartogs (lookup H γ) (lookup A γ)
  hartogs-constant-reading H A γ = Ω♯≡ (λ h → h) (λ h → h)
