{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CohenOrdinaryNotCH {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( isSheaf; ⟨_⟩♯; module Connectives )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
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
import Forcing.CohenBooleanValues

open ZFStructure 𝒮 using ( S; _∈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}

module FromZFC (model : OrdinaryZFC) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  private module Source = Forcing.CohenBooleanValues.FromZFC 𝒮 model sheafS nr using ( H; module OnCardinal )
  open Source using ( H )

  module OnCardinal (κ : S) where

    private module Cohen = Source.OnCardinal κ using ( B; R; complement; complete; lattice; module WithReading )
    open Cohen using ( B; R; lattice; complement; complete )

    module WithReading
      (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))) where

      private module Booleans = Cohen.WithReading reading using ( valid )

      module AtUltrafilter (U : S → Ω♯⁺ ℓ) (filter : Filter B R (fst (Lattice.⊥ᴮ lattice)) U)
        (decides : (b : Pt B) → ⟨ U (fst b) ∨̃ U (fst (Complement.¬ᴮ_ complement b)) ⟩♯) where

        private module Quotient = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter 𝒮 model sheafS nr B lattice complement complete R reading U filter decides using ( Carrier; structure; modelsZFC; ordinaryZFC; sheafQ; GT-⊤ )
        open Quotient public using ( Carrier; modelsZFC; ordinaryZFC; sheafQ )

        structure : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)
        structure = Quotient.structure

        module Model = FOL.Semantics.At structure (sheafTruth (ZFStructure.S structure)) ⊥₀ (⊥₀-rec {A = ZFStructure.S structure}) using ( _⊨_ )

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
