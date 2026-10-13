{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.NameAtomicComparison {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _∧̇_; _⇒̇_; ⊥̇; ∀̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; unary; unary-reading )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce; eqForceAt )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.Names 𝒮 using ( Name; nameAt )
open import Forcing.NameMapSyntax 𝒮 using ( Mapped; mappedAt )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

EqualityComparison : (P T w B R z K s : S) → Ω♯ (ℓ-suc ℓ)
EqualityComparison P T w B R z K s = ∀̃[ t ∶ S ] ∀̃[ s′ ∶ S ] ∀̃[ t′ ∶ S ] ∀̃[ p ∶ S ] ∀̃[ u ∶ S ]
  Name P s ⇒̃ (Name P t ⇒̃ (Mapped K s s′ ⇒̃ (Mapped K t t′ ⇒̃ (Positive P w p ⇒̃ (Entry p u K ⇒̃
    ((EqForce P T w p s t ⇒̃ EqForce B R z u s′ t′)
      ∧̃ (EqForce B R z u s′ t′ ⇒̃ EqForce P T w p s t)))))))

private
  shift₅ : ∀ {n} → Fin n → Fin (suc (suc (suc (suc (suc n)))))
  shift₅ i = suc (suc (suc (suc (suc i))))

  i₀ i₁ i₂ i₃ i₄ : ∀ {n} → Fin (suc (suc (suc (suc (suc n)))))
  i₀ = zero
  i₁ = suc zero
  i₂ = suc (suc zero)
  i₃ = suc (suc (suc zero))
  i₄ = suc (suc (suc (suc zero)))

comparisonAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
comparisonAt P T w B R z K s = ∀̇ (∀̇ (∀̇ (∀̇ (∀̇
  (nameAt (shift₅ P) (shift₅ s) ⇒̇ (nameAt (shift₅ P) i₄ ⇒̇
    (mappedAt (shift₅ K) (shift₅ s) i₃ ⇒̇ (mappedAt (shift₅ K) i₄ i₂ ⇒̇
      (((var i₁ ∈̇ var (shift₅ P)) ∧̇ ((var i₁ ≐ var (shift₅ w)) ⇒̇ ⊥̇)) ⇒̇
        (entryAt i₁ i₀ (shift₅ K) ⇒̇
          ((eqForceAt (shift₅ P) (shift₅ T) (shift₅ w) i₁ (shift₅ s) i₄
            ⇒̇ eqForceAt (shift₅ B) (shift₅ R) (shift₅ z) i₀ i₃ i₂)
            ∧̇ (eqForceAt (shift₅ B) (shift₅ R) (shift₅ z) i₀ i₃ i₂
              ⇒̇ eqForceAt (shift₅ P) (shift₅ T) (shift₅ w) i₁ (shift₅ s) i₄))))))))))))

comparison-reading : ∀ {n} (P T w B R z K s : Fin n) (γ : Vec S n)
  → (γ ⊨ comparisonAt P T w B R z K s)
    ≡ EqualityComparison (lookup P γ) (lookup T γ) (lookup w γ) (lookup B γ)
      (lookup R γ) (lookup z γ) (lookup K γ) (lookup s γ)
comparison-reading P T w B R z K s γ = Ω♯≡ (λ h → h) (λ h → h)

private
  j₀ j₁ j₂ j₃ j₄ j₅ j₆ j₇ : Fin 8
  j₀ = zero
  j₁ = suc zero
  j₂ = suc (suc zero)
  j₃ = suc (suc (suc zero))
  j₄ = suc (suc (suc (suc zero)))
  j₅ = suc (suc (suc (suc (suc zero))))
  j₆ = suc (suc (suc (suc (suc (suc zero)))))
  j₇ = suc (suc (suc (suc (suc (suc (suc zero))))))

comparisonFormula : (P T w B R z K : S) → Formula S 1
comparisonFormula P T w B R z K = unary (comparisonAt j₁ j₂ j₃ j₄ j₅ j₆ j₇ j₀)
  (P ∷ T ∷ w ∷ B ∷ R ∷ z ∷ K ∷ [])

formula-reading : (P T w B R z K s : S)
  → ((s ∷ []) ⊨ comparisonFormula P T w B R z K) ≡ EqualityComparison P T w B R z K s
formula-reading P T w B R z K s = unary-reading (comparisonAt j₁ j₂ j₃ j₄ j₅ j₆ j₇ j₀)
  (P ∷ T ∷ w ∷ B ∷ R ∷ z ∷ K ∷ []) s
