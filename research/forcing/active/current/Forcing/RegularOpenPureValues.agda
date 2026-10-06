{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.RegularOpenPureValues {ℓ} (𝒮 : ZFStructure ℓ) where

open import FOL.ZFStructure using ( module hPropStructure )
open import FOL.Semantics 𝒮 using ( _^_ )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; _≤ᴮ_; Lattice )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AxiomSyntax using ( PureFormula; ZFCAxiom; zfcSentence )
open import Forcing.HartogsSyntax 𝒮 using ( Hartogs )
open import Forcing.Continuum 𝒮 using ( notContinuumSentence )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Positive )
import Forcing.Names
import Forcing.FormulaCode
import Forcing.RegularOpenCompletion
import Forcing.RegularOpenNames
import Forcing.BooleanAxiomValues
import Forcing.FormulaValueInterpretation
import Forcing.RegularOpenFormulas
import Forcing.RegularOpenValues
import Forcing.PureValueNormalization

open hPropStructure 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  module AtOrder (P T w : S) (given : ConditionOrder P T w) where

    private module Completion = Forcing.RegularOpenCompletion.FromZFC.AtOrder 𝒮 model P T w given using ( module Algebra; principal )
    private module Names = Forcing.RegularOpenNames.FromZFC.AtOrder 𝒮 model lem P T w given using ( B; R; to-boolean; to-boolean-valid )
    open Names public using ( B; R )
    open Completion using ( principal )
    private module Algebra = Completion.Algebra using ( lattice; complement; complete )
    open Algebra using ( lattice )

    image : ∀ {n} → S ^ n → S ^ n
    image = Forcing.RegularOpenFormulas.FromZFC.AtOrder.image 𝒮 model lem P T w given

    Named : ∀ {n} → S ^ n → Type ℓ
    Named γ = ∀ i → ⟨ Forcing.Names.Name 𝒮 P (lookup i γ) ⟩

    default-reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))
    default-reading = Forcing.RegularOpenNames.FromZFC.AtOrder.Density.reading
      𝒮 model lem P T w given

    module WithInterpretation (ι : ⊥₀ → S) (constants : (c : ⊥₀) → ⟨ Forcing.Names.Name 𝒮 P (ι c) ⟩) where

      module Poset = Forcing.FormulaCode.Parameters.WithConstants 𝒮 P T w ⊥₀ ι using ( Forces )

      source-value : ∀ {n} → PureFormula n → S ^ n → Pt B
      source-value = Forcing.RegularOpenValues.FromZFC.AtOrder.WithConstants.value 𝒮 model lem P T w given ⊥₀ ι constants

      module WithReading
        (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

        value : ∀ {n} → PureFormula n → S ^ n → Pt B
        value = Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.value
          𝒮 model lem B lattice Algebra.complement Algebra.complete R reading

        private
          reading-path : default-reading ≡ reading
          reading-path = funExt (λ p → funExt (λ q → isSetHProp _ _ (default-reading p q) (reading p q)))

        value-agreement : ∀ {n} (φ : PureFormula n) (γ : S ^ n)
          → source-value φ γ ≡ value φ (image γ)
        value-agreement φ γ = Forcing.PureValueNormalization.FromZFC.AtAlgebra.WithInterpretation.agreement
          𝒮 model lem B lattice Algebra.complement Algebra.complete R default-reading reading
          (λ c → Names.to-boolean (ι c)) (λ c → Names.to-boolean-valid (ι c)) φ (image γ)

        forcing-value : ∀ {n} (φ : PureFormula n) (γ : S ^ n) → Named γ
          → (p : S) → ⟨ Positive P w p ⟩ → Poset.Forces φ γ p ≡ (principal p ≤ᴮ value φ (image γ))
        forcing-value φ γ named p hp = Forcing.RegularOpenValues.FromZFC.AtOrder.WithConstants.forcing-value 𝒮 model lem P T w given ⊥₀ ι constants φ γ named p hp
          ∙ cong (principal p ≤ᴮ_) (value-agreement φ γ)
