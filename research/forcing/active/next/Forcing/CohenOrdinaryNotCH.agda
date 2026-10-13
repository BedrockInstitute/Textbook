{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CohenOrdinaryNotCH {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement )
open import Forcing.Generic 𝒮 using ( Filter )
open import Forcing.HartogsSyntax 𝒮 using ( Hartogs )
open import Forcing.AxiomSyntax using ( PureFormula; Sentence )
open import Forcing.Continuum using ( notContinuumSentence )
import FOL.Semantics
import Forcing.Continuum
import Forcing.Validity
import Forcing.OrdinaryQuotient
import Forcing.Extraction
import Forcing.CohenBooleanValues
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; _∨̄_ )

open ZFStructure 𝒮 using ( S; _∈ˢ_ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Source = Forcing.CohenBooleanValues.FromZFC 𝒮 model describes using ( H; module OnCardinal )
  open Source using ( H )

  module OnCardinal (κ : S) where

    private module Cohen = Source.OnCardinal κ using ( B; R; complement; complete; lattice; module WithReading )
    open Cohen using ( B; R; lattice; complement; complete )

    module WithReading
      (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))) where

      private module Booleans = Cohen.WithReading reading using ( valid )

      module AtUltrafilter (U : S → Ω♯ (ℓ-suc ℓ)) (filter : Filter B R (fst (Lattice.⊥ᴮ lattice)) U)
        (decides : (b : Pt B) → ⟨ U (fst b) ∨̄ U (fst (Complement.¬ᴮ_ complement b)) ⟩♯) where

        private module Quotient = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter 𝒮 model describes B lattice complement complete R reading U filter decides using ( Carrier; structure; modelsZFC; ordinaryZFC; describesQ; GT-⊤ )
        open Quotient public using ( Carrier; modelsZFC; ordinaryZFC )

        structure : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))
        structure = Quotient.structure

        describesQ : Forcing.Extraction.DefinableDescription structure
        describesQ = Quotient.describesQ

        module Model = FOL.Semantics.At structure (stableTruth (ZFStructure.S structure)) ⊥₀ (⊥₀-rec {A = ZFStructure.S structure}) using ( _⊨_ )

        negativeSentence : PureFormula zero
        negativeSentence = notContinuumSentence structure

        private
          models : (φ : Sentence) → Forcing.Validity.AtOrder.Valid 𝒮 B R (fst (Lattice.⊥ᴮ lattice)) φ → ⟨ Model._⊨_ [] φ ⟩♯
          models φ v = Quotient.GT-⊤ φ v

          sentence-agreement : notContinuumSentence 𝒮 ≡ negativeSentence
          sentence-agreement = refl

        abstract
          models-not-continuum : ⟨ Hartogs κ H ⟩♯ → ⟨ Model._⊨_ [] negativeSentence ⟩♯
          models-not-continuum second = subst (λ φ → ⟨ Model._⊨_ [] φ ⟩♯) sentence-agreement
            (models (notContinuumSentence 𝒮) (Booleans.valid second))

          not-continuum : ⟨ Hartogs κ H ⟩♯ → ⟨ Forcing.Continuum.Continuum structure ⇒̃ ⊥̃ ⟩♯
          not-continuum second = subst ⟨_⟩♯
            (Forcing.Continuum.WithConstants.not-continuum-reading structure ⊥₀ (⊥₀-rec {A = ZFStructure.S structure}))
            (models-not-continuum second)
