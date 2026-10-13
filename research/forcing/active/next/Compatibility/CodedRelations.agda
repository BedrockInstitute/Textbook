{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Compatibility.CodedRelations {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( Ω♯≡ )
open import FOL.Syntax
  using ( Formula; var; _∈̇_; _≐_; _∧̇_; _∨̇_; ∀̇∈; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.LevyHierarchy using ( Δ₀; checkΔ₀ )
open import Compatibility.CardinalSyntax 𝒮 using ( Ω; ⋀; ⋁ )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; _∨̄_ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

sglAtˢ : ∀ {n} → Fin n → Fin n → Formula S n
sglAtˢ w u = (var u ∈̇ var w) ∧̇ (∀̇∈ (var w) (var zero ≐ var (suc u)))

isSglΔ : S → S → Ω
isSglΔ w u = (u ∈ˢ w) ∧̃ (⋀ S (λ x → (x ∈ˢ w) ⇒̃ (x ≈ˢ u)))

Δ₀-sglAtˢ : ∀ {n} (w u : Fin n) → Δ₀ (sglAtˢ w u)
Δ₀-sglAtˢ w u = checkΔ₀ (sglAtˢ w u) tt

sglAtˢ-reading : ∀ {n} (w u : Fin n) (γ : Vec S n)
               → (γ ⊨ sglAtˢ w u) ≡ isSglΔ (lookup w γ) (lookup u γ)
sglAtˢ-reading w u γ = Ω♯≡ (λ h → h) (λ h → h)


pairAtˢ : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
pairAtˢ w u v =
    (var u ∈̇ var w)
  ∧̇ ((var v ∈̇ var w)
  ∧̇ (∀̇∈ (var w) ((var zero ≐ var (suc u)) ∨̇ (var zero ≐ var (suc v)))))

isPairΔ : S → S → S → Ω
isPairΔ w u v =
    (u ∈ˢ w)
  ∧̃ ((v ∈ˢ w)
  ∧̃ (⋀ S (λ x → (x ∈ˢ w) ⇒̃ ((x ≈ˢ u) ∨̄ (x ≈ˢ v)))))

Δ₀-pairAtˢ : ∀ {n} (w u v : Fin n) → Δ₀ (pairAtˢ w u v)
Δ₀-pairAtˢ w u v = checkΔ₀ (pairAtˢ w u v) tt

pairAtˢ-reading : ∀ {n} (w u v : Fin n) (γ : Vec S n)
                → (γ ⊨ pairAtˢ w u v)
                  ≡ isPairΔ (lookup w γ) (lookup u γ) (lookup v γ)
pairAtˢ-reading w u v γ = Ω♯≡ (λ h → h) (λ h → h)



prAtˢ : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
prAtˢ q u v =
    (∃̇∈ (var q) (sglAtˢ zero (suc u)))
  ∧̇ ((∃̇∈ (var q) (pairAtˢ zero (suc u) (suc v)))
  ∧̇ (∀̇∈ (var q) (sglAtˢ zero (suc u) ∨̇ pairAtˢ zero (suc u) (suc v))))

isKPairΔ : S → S → S → Ω
isKPairΔ q u v =
    (⋁ S (λ w → (w ∈ˢ q) ∧̃ isSglΔ w u))
  ∧̃ ((⋁ S (λ w → (w ∈ˢ q) ∧̃ isPairΔ w u v))
  ∧̃ (⋀ S (λ w → (w ∈ˢ q) ⇒̃ (isSglΔ w u ∨̄ isPairΔ w u v))))

Δ₀-prAtˢ : ∀ {n} (q u v : Fin n) → Δ₀ (prAtˢ q u v)
Δ₀-prAtˢ q u v = checkΔ₀ (prAtˢ q u v) tt

prAtˢ-reading : ∀ {n} (q u v : Fin n) (γ : Vec S n)
              → (γ ⊨ prAtˢ q u v)
                ≡ isKPairΔ (lookup q γ) (lookup u γ) (lookup v γ)
prAtˢ-reading q u v γ = Ω♯≡ (λ h → h) (λ h → h)



orderAtˢ : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
orderAtˢ o p q = ∃̇∈ (var o) (prAtˢ zero (suc p) (suc q))

refinesΔ : S → S → S → Ω
refinesΔ o p q = ⋁ S (λ z → (z ∈ˢ o) ∧̃ isKPairΔ z p q)

Δ₀-orderAtˢ : ∀ {n} (o p q : Fin n) → Δ₀ (orderAtˢ o p q)
Δ₀-orderAtˢ o p q = checkΔ₀ (orderAtˢ o p q) tt

orderAtˢ-reading : ∀ {n} (o p q : Fin n) (γ : Vec S n)
                 → (γ ⊨ orderAtˢ o p q)
                   ≡ refinesΔ (lookup o γ) (lookup p γ) (lookup q γ)
orderAtˢ-reading o p q γ = Ω♯≡ (λ h → h) (λ h → h)
