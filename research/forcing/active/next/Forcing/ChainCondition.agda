{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.ChainCondition {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _∧̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.Coding 𝒮 using ( entryAt )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE; cardinalLEAt )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

Compatible : S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
Compatible B R z p q = ∃̄[ r ∶ S ] Below B R z r p ∧̃ Below B R z r q

Antichain : S → S → S → S → Ω♯ (ℓ-suc ℓ)
Antichain B R z A = ∀̃[ p ∶ S ] (p ∈ˢ A) ⇒̃
  (∀̃[ q ∶ S ] (q ∈ˢ A) ⇒̃ (Compatible B R z p q ⇒̃ (p ≈ˢ q)))

PositiveSubset : S → S → S → Ω♯ (ℓ-suc ℓ)
PositiveSubset B z A = ∀̃[ p ∶ S ] (p ∈ˢ A) ⇒̃ Positive B z p

CountableChainCondition : S → S → S → S → Ω♯ (ℓ-suc ℓ)
CountableChainCondition ω B R z = ∀̃[ A ∶ S ]
  (PositiveSubset B z A ∧̃ Antichain B R z A) ⇒̃ CardinalLE A ω

positiveAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Formula K n
positiveAt B z p = (var p ∈̇ var B) ∧̇ ((var p ≐ var z) ⇒̇ ⊥̇)

belowAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Formula K n
belowAt B R z r p = (var r ∈̇ var B) ∧̇ (((var r ≐ var z) ⇒̇ ⊥̇) ∧̇ entryAt r p R)

compatibleAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Formula K n
compatibleAt B R z p q = ∃̇
  (belowAt (suc B) (suc R) (suc z) zero (suc p) ∧̇ belowAt (suc B) (suc R) (suc z) zero (suc q))

antichainAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Fin n → Formula K n
antichainAt B R z A = ∀̇∈ (var A) (∀̇∈ (var (suc A))
  (compatibleAt (suc (suc B)) (suc (suc R)) (suc (suc z)) (suc zero) zero
    ⇒̇ (var (suc zero) ≐ var zero)))

positiveSubsetAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Formula K n
positiveSubsetAt B z A = ∀̇∈ (var A) (positiveAt (suc B) (suc z) zero)

countableChainAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Fin n → Formula K n
countableChainAt ω B R z = ∀̇
  ((positiveSubsetAt (suc B) (suc z) zero ∧̇ antichainAt (suc B) (suc R) (suc z) zero)
    ⇒̇ cardinalLEAt zero (suc ω))

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  open At K ι using ( _⊨_ )

  positive-reading : ∀ {n} (B z p : Fin n) (γ : Vec S n)
    → (γ ⊨ positiveAt B z p) ≡ Positive (lookup B γ) (lookup z γ) (lookup p γ)
  positive-reading B z p γ = Ω♯≡ (λ h → h) (λ h → h)

  below-reading : ∀ {n} (B R z r p : Fin n) (γ : Vec S n)
    → (γ ⊨ belowAt B R z r p) ≡ Below (lookup B γ) (lookup R γ) (lookup z γ) (lookup r γ) (lookup p γ)
  below-reading B R z r p γ = Ω♯≡ (λ h → h) (λ h → h)

  compatible-reading : ∀ {n} (B R z p q : Fin n) (γ : Vec S n)
    → (γ ⊨ compatibleAt B R z p q) ≡ Compatible (lookup B γ) (lookup R γ) (lookup z γ) (lookup p γ) (lookup q γ)
  compatible-reading B R z p q γ = Ω♯≡ (λ h → h) (λ h → h)

  antichain-reading : ∀ {n} (B R z A : Fin n) (γ : Vec S n)
    → (γ ⊨ antichainAt B R z A) ≡ Antichain (lookup B γ) (lookup R γ) (lookup z γ) (lookup A γ)
  antichain-reading B R z A γ = Ω♯≡ (λ h → h) (λ h → h)

  positive-subset-reading : ∀ {n} (B z A : Fin n) (γ : Vec S n)
    → (γ ⊨ positiveSubsetAt B z A) ≡ PositiveSubset (lookup B γ) (lookup z γ) (lookup A γ)
  positive-subset-reading B z A γ = Ω♯≡ (λ h → h) (λ h → h)

  countable-chain-reading : ∀ {n} (ω B R z : Fin n) (γ : Vec S n)
    → (γ ⊨ countableChainAt ω B R z)
      ≡ CountableChainCondition (lookup ω γ) (lookup B γ) (lookup R γ) (lookup z γ)
  countable-chain-reading ω B R z γ = Ω♯≡ (λ h → h) (λ h → h)
