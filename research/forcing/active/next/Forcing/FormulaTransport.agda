{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.FormulaTransport {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
import Forcing.FormulaCongruence
import Forcing.FormulaInference
import Forcing.ConditionOrder
open import Forcing.Stable using ( _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Congruences = Forcing.FormulaCongruence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( below-refl )

    module WithConstants {κ} (K : Type κ) (ι : K → S)
      (constants : (c : K) → ⟨ Name B (ι c) ⟩♯) where

      private module General = Congruences.AtOrder.WithConstants B R z order K ι constants using ( Equated; Named; forces-congr-below )
      module Inference = Forcing.FormulaInference.AtOrder.WithConstants 𝒮 B R z order K ι using ( Witnesses; disjunction-density; disjunction-from-density; existential-density; existential-from-density; implication-elim; implication-intro; module Compiled )
      module Compiled = Inference.Compiled
      open General public using ( Named; Equated )
      open Compiled using ( Forces )

      opaque
        along : ∀ {n} (φ : Formula K n) (γ δ : Vec S n) → Named γ → Named δ
          → (p : S) → ⟨ Positive B z p ⟩♯ → Equated p γ δ
          → Forces φ γ p ≡ Forces φ δ p
        along φ γ δ left right p positive equal = General.forces-congr-below φ γ δ left right
          p (fst positive) equal p (Conditions.below-refl p (fst positive) (snd positive))
