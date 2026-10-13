{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.NameMapSyntax {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( Ω♯≡; ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _⇒̇_; ∃̇_; ∀̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt; kPairAt )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Relabel : S → (S → S → Ω♯ (ℓ-suc ℓ)) → S → S → Ω♯ (ℓ-suc ℓ)
Relabel K D x p = ∃̄[ a ∶ S ] ∃̄[ b ∶ S ] Entry a b x ∧̃
  (∃̄[ s ∶ S ] D a s ∧̃ (∃̄[ c ∶ S ] Entry b c K ∧̃ KPair p s c))

Weighted : S → S → S → S → Ω♯ (ℓ-suc ℓ)
Weighted K F = Relabel K (λ a s → Entry a s F)

Step : S → S → S → S → Ω♯ (ℓ-suc ℓ)
Step K F x t = (∀̃[ a ∶ S ] ∀̃[ b ∶ S ] Entry a b x ⇒̃ (∃̄[ s ∶ S ] Entry a s F))
  ∧̃ (∀̃[ p ∶ S ] ((p ∈ˢ t) ⇒̃ Weighted K F x p) ∧̃ (Weighted K F x p ⇒̃ (p ∈ˢ t)))

Graph : S → S → Ω♯ (ℓ-suc ℓ)
Graph K F = (∀̃[ p ∶ S ] (p ∈ˢ F) ⇒̃ (∃̄[ x ∶ S ] ∃̄[ t ∶ S ] KPair p x t))
  ∧̃ (∀̃[ x ∶ S ] ∀̃[ t ∶ S ] Entry x t F ⇒̃ Step K F x t)

Mapped : S → S → S → Ω♯ (ℓ-suc ℓ)
Mapped K x t = ∃̄[ F ∶ S ] Graph K F ∧̃ Entry x t F

Body : S → S → S → Ω♯ (ℓ-suc ℓ)
Body K = Relabel K (Mapped K)

relabelling : (K : S) (D E : S → S → Ω♯ (ℓ-suc ℓ)) (x p : S)
  → ((a b : S) → ⟨ Entry a b x ⟩♯ → (s : S) → ⟨ D a s ⟩♯ → ⟨ E a s ⟩♯)
  → ⟨ Relabel K D x p ⟩♯ → ⟨ Relabel K E x p ⟩♯
relabelling K D E x p include = map¬¬ (λ { (a , labels) → a ,
  map¬¬ (λ { (b , source , outputs) → b , source ,
    map¬¬ (λ { (s , mapped , coefficients) → s , include a b source s mapped , coefficients }) outputs }) labels })

private
  shift₂ : ∀ {n} → Fin n → Fin (suc (suc n))
  shift₂ i = suc (suc i)

  shift₃ : ∀ {n} → Fin n → Fin (suc (suc (suc n)))
  shift₃ i = suc (shift₂ i)

  shift₄ : ∀ {n} → Fin n → Fin (suc (suc (suc (suc n))))
  shift₄ i = suc (shift₃ i)

weightedAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Formula S n
weightedAt K F x p = ∃̇ (∃̇ (entryAt (suc zero) zero (shift₂ x) ∧̇
  ∃̇ (entryAt (suc (suc zero)) zero (shift₃ F) ∧̇
    ∃̇ (entryAt (suc (suc zero)) zero (shift₄ K) ∧̇ kPairAt (shift₄ p) (suc zero) zero))))

weighted-reading : ∀ {n} (K F x p : Fin n) (γ : Vec S n)
  → (γ ⊨ weightedAt K F x p) ≡ Weighted (lookup K γ) (lookup F γ) (lookup x γ) (lookup p γ)
weighted-reading K F x p γ = Ω♯≡ (λ h → h) (λ h → h)

stepAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Formula S n
stepAt K F x t = (∀̇ (∀̇ (entryAt (suc zero) zero (shift₂ x)
  ⇒̇ ∃̇ (entryAt (suc (suc zero)) zero (shift₃ F)))))
  ∧̇ (∀̇ (((var zero ∈̇ var (suc t)) ⇒̇ weightedAt (suc K) (suc F) (suc x) zero)
    ∧̇ (weightedAt (suc K) (suc F) (suc x) zero ⇒̇ (var zero ∈̇ var (suc t)))))

step-reading : ∀ {n} (K F x t : Fin n) (γ : Vec S n)
  → (γ ⊨ stepAt K F x t) ≡ Step (lookup K γ) (lookup F γ) (lookup x γ) (lookup t γ)
step-reading K F x t γ = Ω♯≡ (λ h → h) (λ h → h)

graphAt : ∀ {n} → Fin n → Fin n → Formula S n
graphAt K F = (∀̇∈ (var F) (∃̇ (∃̇ (kPairAt (suc (suc zero)) (suc zero) zero))))
  ∧̇ (∀̇ (∀̇ (entryAt (suc zero) zero (shift₂ F)
    ⇒̇ stepAt (shift₂ K) (shift₂ F) (suc zero) zero)))

graph-reading : ∀ {n} (K F : Fin n) (γ : Vec S n)
  → (γ ⊨ graphAt K F) ≡ Graph (lookup K γ) (lookup F γ)
graph-reading K F γ = Ω♯≡ (λ h → h) (λ h → h)

mappedAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
mappedAt K x t = ∃̇ (graphAt (suc K) zero ∧̇ entryAt (suc x) (suc t) zero)

mapped-reading : ∀ {n} (K x t : Fin n) (γ : Vec S n)
  → (γ ⊨ mappedAt K x t) ≡ Mapped (lookup K γ) (lookup x γ) (lookup t γ)
mapped-reading K x t γ = Ω♯≡ (λ h → h) (λ h → h)
