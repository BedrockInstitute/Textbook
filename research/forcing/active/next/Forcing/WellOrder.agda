{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.WellOrder {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( Ω♯≡; ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ¬̇_; ∃̇_; ∀̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; unary; unary-reading )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Irreflexive : S → S → Ω♯ (ℓ-suc ℓ)
Irreflexive A W = ∀̃[ x ∶ S ] (x ∈ˢ A) ⇒̃ (Entry x x W ⇒̃ ⊥̃)

Transitive : S → S → Ω♯ (ℓ-suc ℓ)
Transitive A W = ∀̃[ x ∶ S ] (x ∈ˢ A) ⇒̃ (∀̃[ y ∶ S ] (y ∈ˢ A) ⇒̃
  (∀̃[ v ∶ S ] (v ∈ˢ A) ⇒̃ (Entry x y W ⇒̃ (Entry y v W ⇒̃ Entry x v W))))

Comparable : S → S → Ω♯ (ℓ-suc ℓ)
Comparable A W = ∀̃[ x ∶ S ] (x ∈ˢ A) ⇒̃ (∀̃[ y ∶ S ] (y ∈ˢ A) ⇒̃
  ((x ≈ˢ y) ∨̄ (Entry x y W ∨̄ Entry y x W)))

Minimum : S → S → Ω♯ (ℓ-suc ℓ)
Minimum A W = ∀̃[ D ∶ S ]
  ((D ⊆ˢ A) ∧̃ (∃̄[ x ∶ S ] x ∈ˢ D)) ⇒̃
  (∃̄[ x ∶ S ] (x ∈ˢ D) ∧̃ (∀̃[ y ∶ S ] (y ∈ˢ D) ⇒̃ (Entry y x W ⇒̃ ⊥̃)))

WellOrder : S → S → Ω♯ (ℓ-suc ℓ)
WellOrder A W = Irreflexive A W ∧̃ (Transitive A W ∧̃ (Comparable A W ∧̃ Minimum A W))

subsetAt : ∀ {n} → Fin n → Fin n → Formula S n
subsetAt D A = ∀̇∈ (var D) (var zero ∈̇ var (suc A))

wellOrderAt : ∀ {n} → Fin n → Fin n → Formula S n
wellOrderAt A W =
  (∀̇∈ (var A) (¬̇ entryAt zero zero (suc W))) ∧̇
  ((∀̇∈ (var A) (∀̇∈ (var (suc A)) (∀̇∈ (var (suc (suc A)))
    (entryAt (suc (suc zero)) (suc zero) (suc (suc (suc W))) ⇒̇
      (entryAt (suc zero) zero (suc (suc (suc W))) ⇒̇
        entryAt (suc (suc zero)) zero (suc (suc (suc W)))))))) ∧̇
  ((∀̇∈ (var A) (∀̇∈ (var (suc A))
    ((var (suc zero) ≐ var zero) ∨̇
      (entryAt (suc zero) zero (suc (suc W)) ∨̇
        entryAt zero (suc zero) (suc (suc W)))))) ∧̇
  (∀̇ ((subsetAt zero (suc A) ∧̇ ∃̇ (var zero ∈̇ var (suc zero))) ⇒̇
    ∃̇ ((var zero ∈̇ var (suc zero)) ∧̇
      ∀̇∈ (var (suc zero)) (¬̇ entryAt zero (suc zero) (suc (suc (suc W)))))))))

well-order-reading : ∀ {n} (A W : Fin n) (γ : Vec S n)
  → (γ ⊨ wellOrderAt A W) ≡ WellOrder (lookup A γ) (lookup W γ)
well-order-reading A W γ = Ω♯≡ (λ h → h) (λ h → h)

wellOrderFormula : S → Formula S 1
wellOrderFormula A = unary (wellOrderAt (suc zero) zero) (A ∷ [])

formula-reading : (A W : S) → ((W ∷ []) ⊨ wellOrderFormula A) ≡ WellOrder A W
formula-reading A W = unary-reading (wellOrderAt (suc zero) zero) (A ∷ []) W
  ∙ well-order-reading (suc zero) zero (W ∷ A ∷ [])

wellOrderSentence : S → Formula S zero
wellOrderSentence A = ∃̇ wellOrderFormula A

sentence-reading : (A : S) → ([] ⊨ wellOrderSentence A) ≡ (∃̄[ W ∶ S ] WellOrder A W)
sentence-reading A = cong (λ P → ∃̄[ W ∶ S ] P W) (funExt (formula-reading A))

HasWellOrder : Type (ℓ-suc ℓ)
HasWellOrder = (A : S) → ⟨ ∃̄[ W ∶ S ] WellOrder A W ⟩♯
