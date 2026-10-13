{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.OrderTypeSyntax {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _⇒̇_; ∃̇_; ∀̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt; kPairAt )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinalAt; module WithConstants )
open import Forcing.RecursionSyntax 𝒮 using ( Coverage )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Bounded : S → S → Ω♯ (ℓ-suc ℓ)
Bounded D F = ∀̃[ p ∶ S ] (p ∈ˢ F) ⇒̃ (∃̄[ x ∶ S ] ∃̄[ t ∶ S ] (x ∈ˢ D) ∧̃ KPair p x t)

Body : S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
Body D W F x z = ∃̄[ y ∶ S ] (y ∈ˢ D) ∧̃ (Entry y x W ∧̃ Entry y z F)

Steps : S → S → S → Ω♯ (ℓ-suc ℓ)
Steps D W F = ∀̃[ x ∶ S ] ∀̃[ t ∶ S ] Entry x t F ⇒̃
  (∀̃[ z ∶ S ] ((z ∈ˢ t) ⇒̃ Body D W F x z) ∧̃ (Body D W F x z ⇒̃ (z ∈ˢ t)))

Collapse : S → S → S → Ω♯ (ℓ-suc ℓ)
Collapse D W F = Bounded D F ∧̃ (Coverage F D ∧̃ Steps D W F)

Range : S → S → Ω♯ (ℓ-suc ℓ)
Range A F = ∀̃[ t ∶ S ] ((t ∈ˢ A) ⇒̃ (∃̄[ x ∶ S ] Entry x t F))
  ∧̃ ((∃̄[ x ∶ S ] Entry x t F) ⇒̃ (t ∈ˢ A))

OrderType : S → S → S → Ω♯ (ℓ-suc ℓ)
OrderType D W A = Ordinal A ∧̃ (∃̄[ F ∶ S ] Collapse D W F ∧̃ Range A F)

boundedAt : ∀ {n} → Fin n → Fin n → Formula S n
boundedAt D F = ∀̇∈ (var F) (∃̇ (∃̇
  ((var (suc zero) ∈̇ var (suc (suc (suc D)))) ∧̇ kPairAt (suc (suc zero)) (suc zero) zero)))

coverageAt : ∀ {n} → Fin n → Fin n → Formula S n
coverageAt F D = ∀̇∈ (var D) (∃̇ (entryAt (suc zero) zero (suc (suc F))))

bodyAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
bodyAt D W F x z = ∃̇ ((var zero ∈̇ var (suc D))
  ∧̇ (entryAt zero (suc x) (suc W) ∧̇ entryAt zero (suc z) (suc F)))

stepsAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
stepsAt D W F = ∀̇ (∀̇ (entryAt (suc zero) zero (suc (suc F)) ⇒̇
  ∀̇ (((var zero ∈̇ var (suc zero))
      ⇒̇ bodyAt (suc (suc (suc D))) (suc (suc (suc W))) (suc (suc (suc F))) (suc (suc zero)) zero)
    ∧̇ (bodyAt (suc (suc (suc D))) (suc (suc (suc W))) (suc (suc (suc F))) (suc (suc zero)) zero
      ⇒̇ (var zero ∈̇ var (suc zero))))))

collapseAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
collapseAt D W F = boundedAt D F ∧̇ (coverageAt F D ∧̇ stepsAt D W F)

rangeAt : ∀ {n} → Fin n → Fin n → Formula S n
rangeAt A F = ∀̇ (((var zero ∈̇ var (suc A)) ⇒̇ ∃̇ (entryAt zero (suc zero) (suc (suc F))))
  ∧̇ ((∃̇ (entryAt zero (suc zero) (suc (suc F)))) ⇒̇ (var zero ∈̇ var (suc A))))

orderTypeAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
orderTypeAt D W A = ordinalAt A ∧̇ ∃̇ (collapseAt (suc D) (suc W) zero ∧̇ rangeAt (suc A) zero)

collapse-reading : ∀ {n} (D W F : Fin n) (γ : Vec S n)
  → (γ ⊨ collapseAt D W F) ≡ Collapse (lookup D γ) (lookup W γ) (lookup F γ)
collapse-reading D W F γ = Ω♯≡ (λ h → h) (λ h → h)

range-reading : ∀ {n} (A F : Fin n) (γ : Vec S n)
  → (γ ⊨ rangeAt A F) ≡ Range (lookup A γ) (lookup F γ)
range-reading A F γ = Ω♯≡ (λ h → h) (λ h → h)

order-type-reading : ∀ {n} (D W A : Fin n) (γ : Vec S n)
  → (γ ⊨ orderTypeAt D W A) ≡ OrderType (lookup D γ) (lookup W γ) (lookup A γ)
order-type-reading D W A γ = Ω♯≡ (λ h → h) (λ h → h)
