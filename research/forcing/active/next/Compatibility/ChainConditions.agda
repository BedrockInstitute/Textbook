{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Compatibility.ChainConditions {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _∧̇_; _⇒̇_; ∀̇∈; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.LevyHierarchy using ( Δ₀; checkΔ₀ )
open import Compatibility.CardinalSyntax 𝒮 using ( Ω; ⋀; ⋁; injectable )
open import Compatibility.CodedRelations 𝒮 using ( refinesΔ; orderAtˢ )
open import Compatibility.FiniteSyntax 𝒮 using ( subsetΔ )
open import Forcing.Stable using ( _∧̃_; _⇒̃_ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

compatAtˢ : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Formula S n
compatAtˢ c o p q =
  ∃̇∈ (var c) (orderAtˢ (suc o) zero (suc p) ∧̇ orderAtˢ (suc o) zero (suc q))

compatibleΔ : S → S → S → S → Ω
compatibleΔ c o p q =
  ⋁ S (λ r → (r ∈ˢ c) ∧̃ (refinesΔ o r p ∧̃ refinesΔ o r q))

Δ₀-compatAtˢ : ∀ {n} (c o p q : Fin n) → Δ₀ (compatAtˢ c o p q)
Δ₀-compatAtˢ c o p q = checkΔ₀ (compatAtˢ c o p q) tt

compatAtˢ-reading : ∀ {n} (c o p q : Fin n) (γ : Vec S n)
                  → (γ ⊨ compatAtˢ c o p q)
                    ≡ compatibleΔ (lookup c γ) (lookup o γ)
                                  (lookup p γ) (lookup q γ)
compatAtˢ-reading c o p q γ = Ω♯≡ (λ h → h) (λ h → h)

predenseAtˢ : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
predenseAtˢ c o d =
  ∀̇∈ (var c)
     (∃̇∈ (var (suc d))
         (compatAtˢ (suc (suc c)) (suc (suc o)) zero (suc zero)))

predenseΔ : S → S → S → Ω
predenseΔ c o d =
  ⋀ S (λ q → (q ∈ˢ c) ⇒̃ (⋁ S (λ p → (p ∈ˢ d) ∧̃ compatibleΔ c o p q)))

Δ₀-predenseAtˢ : ∀ {n} (c o d : Fin n) → Δ₀ (predenseAtˢ c o d)
Δ₀-predenseAtˢ c o d = checkΔ₀ (predenseAtˢ c o d) tt

predenseAtˢ-reading : ∀ {n} (c o d : Fin n) (γ : Vec S n)
                    → (γ ⊨ predenseAtˢ c o d)
                      ≡ predenseΔ (lookup c γ) (lookup o γ) (lookup d γ)
predenseAtˢ-reading c o d γ = Ω♯≡ (λ h → h) (λ h → h)

antichainAtˢ : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
antichainAtˢ c o d =
  ∀̇∈ (var c)
     ((var zero ∈̇ var (suc d))
       ⇒̇ (∀̇∈ (var (suc c))
             ((var zero ∈̇ var (suc (suc d)))
               ⇒̇ (compatAtˢ (suc (suc c)) (suc (suc o)) (suc zero) zero
                   ⇒̇ (var (suc zero) ≐ var zero)))))


antichainΔ : S → S → S → Ω
antichainΔ c o d =
  ⋀ S (λ p → (p ∈ˢ c) ⇒̃ ((p ∈ˢ d) ⇒̃
    ⋀ S (λ q → (q ∈ˢ c) ⇒̃ ((q ∈ˢ d) ⇒̃
      (compatibleΔ c o p q ⇒̃ (p ≈ˢ q))))))

Δ₀-antichainAtˢ : ∀ {n} (c o d : Fin n) → Δ₀ (antichainAtˢ c o d)
Δ₀-antichainAtˢ c o d = checkΔ₀ (antichainAtˢ c o d) tt

antichainAtˢ-reading : ∀ {n} (c o d : Fin n) (γ : Vec S n)
                     → (γ ⊨ antichainAtˢ c o d)
                       ≡ antichainΔ (lookup c γ) (lookup o γ) (lookup d γ)
antichainAtˢ-reading c o d γ = Ω♯≡ (λ h → h) (λ h → h)

maximalΔ : S → S → S → Ω
maximalΔ c o d = antichainΔ c o d ∧̃ predenseΔ c o d

countableΔ : S → S → Ω
countableΔ w d = injectable d w

CCC₁ᴵ CCC₂ᴵ CCC₃ᴵ : S → S → S → Ω


CCC₁ᴵ c o w =
  ⋀ S (λ d → ((subsetΔ d c) ∧̃ maximalΔ c o d) ⇒̃ countableΔ w d)


CCC₂ᴵ c o w =
  ⋀ S (λ d → ((subsetΔ d c) ∧̃ antichainΔ c o d) ⇒̃ countableΔ w d)


CCC₃ᴵ c o w =
  ⋀ S (λ d → ((subsetΔ d c) ∧̃ predenseΔ c o d)
        ⇒̃ ⋁ S (λ e → ((subsetΔ e d) ∧̃ predenseΔ c o e) ∧̃ countableΔ w e))
