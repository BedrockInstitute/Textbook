{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Generic {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; con; var; _∈̇_; _≐_; _∧̇_; _⇒̇_; ⊥̇ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; ℩; ℩-spec )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Positive : S → S → S → Ω♯ (ℓ-suc ℓ)
Positive B z p = (p ∈ˢ B) ∧̃ ((p ≈ˢ z) ⇒̃ ⊥̃)

positiveFormula : S → S → Formula S 1
positiveFormula B z = (var zero ∈̇ con B) ∧̇ ((var zero ≐ con z) ⇒̇ ⊥̇)

positiveFormula-reading : (B z p : S)
  → ((p ∷ []) ⊨ positiveFormula B z) ≡ Positive B z p
positiveFormula-reading B z p = Ω♯≡ (λ h → h) (λ h → h)

GlobalDense : S → S → S → S → Ω♯ (ℓ-suc ℓ)
GlobalDense B R z D = ∀̃[ p ∶ S ] Positive B z p
  ⇒̃ (∃̄[ q ∶ S ] Below B R z q p ∧̃ (q ∈ˢ D))

record Filter (B R z : S) (U : S → Ω♯ (ℓ-suc ℓ)) : Type (ℓ-suc ℓ) where
  field
    inhabited : ⟨ ∃̄[ p ∶ S ] U p ⟩♯
    proper : (p : S) → ⟨ U p ⟩♯ → ⟨ Positive B z p ⟩♯
    upward : (p q : S) → ⟨ U p ⟩♯ → ⟨ Positive B z q ⟩♯ → ⟨ Entry p q R ⟩♯ → ⟨ U q ⟩♯
    directed : (p q : S) → ⟨ U p ⟩♯ → ⟨ U q ⟩♯
      → ⟨ ∃̄[ r ∶ S ] U r ∧̃ (Below B R z r p ∧̃ Below B R z r q) ⟩♯

record Generic (B R z : S) (U : S → Ω♯ (ℓ-suc ℓ)) : Type (ℓ-suc ℓ) where
  field
    filter : Filter B R z U
    meets : (D : S) → ⟨ GlobalDense B R z D ⟩♯ → ⟨ ∃̄[ p ∶ S ] U p ∧̃ (p ∈ˢ D) ⟩♯

  open Filter filter public

Truth : (S → Ω♯ (ℓ-suc ℓ)) → (S → Ω♯ (ℓ-suc ℓ)) → Ω♯ (ℓ-suc ℓ)
Truth U P = ∃̄[ p ∶ S ] U p ∧̃ P p

module WithSeparation
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))) where

  positiveCarrier : S → S → S
  positiveCarrier B z = ℩ (separate B (positiveFormula B z))

  positiveCarrier-reading : (B z p : S)
    → (p ∈ˢ positiveCarrier B z) ≡ Positive B z p
  positiveCarrier-reading B z p = ℩-spec (separate B (positiveFormula B z)) p
    ∙ Ω♯≡ (λ { (_ , h) → h }) (λ h → fst h , h)
