{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.RegularOpenValues {ℓ} (𝒮 : ZFStructure ℓ) where

open import FOL.ZFStructure using ( module hPropStructure )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( _^_ )
open import Forcing.Generic 𝒮 using ( Generic; Truth; Positive )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; _≤ᴮ_ )
import Forcing.FormulaBoolean
import Forcing.RegularOpenTruth

open hPropStructure 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module Comparisons = Forcing.RegularOpenTruth.FromZFC 𝒮 model lem
  private module FormulaValues = Forcing.FormulaBoolean.FromZFC 𝒮 model

  module AtOrder (P T w : S) (given : ConditionOrder P T w) where

    module Comparison = Comparisons.AtOrder P T w given
    module Names = Comparison.Names
    module Completion = Names.Density.Completion
    module Algebra = Completion.Algebra
    open Names using ( B; R; z; to-boolean; to-boolean-valid )
    module Values = FormulaValues.AtAlgebra lem B Algebra.lattice Algebra.complement Algebra.complete R Names.Density.reading

    module WithConstants {κ} (K : Type κ) (ι : K → S)
      (constants : (c : K) → ⟨ Name P (ι c) ⟩) where

      module Formulas = Comparison.Formulas.WithConstants K ι constants
      module Boolean = Values.WithConstants K (λ c → to-boolean (ι c)) (λ c → to-boolean-valid (ι c))

      value : ∀ {n} → Formula K n → S ^ n → Pt B
      value φ γ = Boolean.value φ (Comparison.Formulas.image γ)

      forcing-value : ∀ {n} (φ : Formula K n) (γ : S ^ n) → Comparison.Formulas.Named P γ
        → (p : S) → ⟨ Positive P w p ⟩
        → Formulas.Old.Forces φ γ p ≡ (Completion.principal p ≤ᴮ value φ γ)
      forcing-value φ γ named p positive = Formulas.agreement φ γ named p positive
        ∙ sym (Boolean.value-reading φ (Comparison.Formulas.image γ) (Comparison.Formulas.image-named γ)
          (Completion.principal p) (Completion.principal-nonzero p positive))

      module AtGeneric (U : S → hProp ℓ) (generic : Generic P T w U) where

        private module SourceTruth = Comparison.AtFilter.WithConstants U (Generic.filter generic) K ι constants
        private module BooleanTruth = Boolean.AtFilter (Comparison.Generics.forward U) (Generic.filter (Comparison.Generics.to-generic U generic))

        generic-value : ∀ {n} (φ : Formula K n) (γ : S ^ n) → Comparison.Formulas.Named P γ
          → Truth U (Formulas.Old.Forces φ γ) ≡ Comparison.Generics.forward U (fst (value φ γ))
        generic-value φ γ named = SourceTruth.agreement φ γ named
          ∙ BooleanTruth.value-truth φ (Comparison.Formulas.image γ) (Comparison.Formulas.image-named γ)
