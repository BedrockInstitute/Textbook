{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CheckSyntax {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( Ω♯≡; ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _⇒̇_; ∃̇_; ∀̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt; kPairAt )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Weighted : S → S → S → S → Ω♯ (ℓ-suc ℓ)
Weighted b F x p = ∃̄[ y ∶ S ] (y ∈ˢ x) ∧̃
  (∃̄[ s ∶ S ] Entry y s F ∧̃ KPair p s b)

Step : S → S → S → S → Ω♯ (ℓ-suc ℓ)
Step b F x t = (∀̃[ y ∶ S ] (y ∈ˢ x) ⇒̃ (∃̄[ s ∶ S ] Entry y s F))
  ∧̃ (∀̃[ p ∶ S ] ((p ∈ˢ t) ⇒̃ Weighted b F x p)
    ∧̃ (Weighted b F x p ⇒̃ (p ∈ˢ t)))

Graph : S → S → Ω♯ (ℓ-suc ℓ)
Graph b F = (∀̃[ p ∶ S ] (p ∈ˢ F) ⇒̃ (∃̄[ x ∶ S ] ∃̄[ t ∶ S ] KPair p x t))
  ∧̃ (∀̃[ x ∶ S ] ∀̃[ t ∶ S ] Entry x t F ⇒̃ Step b F x t)

Check : S → S → S → Ω♯ (ℓ-suc ℓ)
Check b x t = ∃̄[ F ∶ S ] Graph b F ∧̃ Entry x t F

weightedAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Formula S n
weightedAt b F x p = ∃̇ ((var zero ∈̇ var (suc x)) ∧̇
  ∃̇ (entryAt (suc zero) zero (suc (suc F))
    ∧̇ kPairAt (suc (suc p)) zero (suc (suc b))))

weighted-reading : ∀ {n} (b F x p : Fin n) (γ : Vec S n)
  → (γ ⊨ weightedAt b F x p) ≡ Weighted (lookup b γ) (lookup F γ) (lookup x γ) (lookup p γ)
weighted-reading b F x p γ = Ω♯≡ (λ h → h) (λ h → h)

stepAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Formula S n
stepAt b F x t = (∀̇∈ (var x) (∃̇ (entryAt (suc zero) zero (suc (suc F)))))
  ∧̇ (∀̇ (((var zero ∈̇ var (suc t)) ⇒̇ weightedAt (suc b) (suc F) (suc x) zero)
    ∧̇ (weightedAt (suc b) (suc F) (suc x) zero ⇒̇ (var zero ∈̇ var (suc t)))))

step-reading : ∀ {n} (b F x t : Fin n) (γ : Vec S n)
  → (γ ⊨ stepAt b F x t) ≡ Step (lookup b γ) (lookup F γ) (lookup x γ) (lookup t γ)
step-reading b F x t γ = Ω♯≡ (λ h → h) (λ h → h)

graphAt : ∀ {n} → Fin n → Fin n → Formula S n
graphAt b F = (∀̇∈ (var F) (∃̇ (∃̇ (kPairAt (suc (suc zero)) (suc zero) zero))))
  ∧̇ (∀̇ (∀̇ (entryAt (suc zero) zero (suc (suc F))
    ⇒̇ stepAt (suc (suc b)) (suc (suc F)) (suc zero) zero)))

graph-reading : ∀ {n} (b F : Fin n) (γ : Vec S n)
  → (γ ⊨ graphAt b F) ≡ Graph (lookup b γ) (lookup F γ)
graph-reading b F γ = Ω♯≡ (λ h → h) (λ h → h)

checkAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
checkAt b x t = ∃̇ (graphAt (suc b) zero ∧̇ entryAt (suc x) (suc t) zero)

check-reading : ∀ {n} (b x t : Fin n) (γ : Vec S n)
  → (γ ⊨ checkAt b x t) ≡ Check (lookup b γ) (lookup x γ) (lookup t γ)
check-reading b x t γ = Ω♯≡ (λ h → h) (λ h → h)

child : (b x t y : S) → ⟨ Check b x t ⟩♯ → ⟨ y ∈ˢ x ⟩♯
  → ⟨ ∃̄[ s ∶ S ] Check b y s ⟩♯
child b x t y h hy = rec¬¬ (∃̄[ s ∶ S ] Check b y s)
  (λ { (F , good , root) → map¬¬
    (λ { (s , entry) → s , ∣ F , good , entry ∣¬¬ }) (fst (snd good x t root) y hy) }) h
