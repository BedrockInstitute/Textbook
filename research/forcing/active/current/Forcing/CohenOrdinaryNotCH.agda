{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.CohenOrdinaryNotCH {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement )
open import Forcing.Generic 𝒮 using ( Filter )
open import Forcing.HartogsSyntax 𝒮 using ( Hartogs )
open import Forcing.AxiomSyntax using ( PureFormula )
import FOL.Semantics
import Forcing.Continuum
import Forcing.OrdinaryQuotient
import Forcing.CohenBooleanValues

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module Source = Forcing.CohenBooleanValues.FromZFC 𝒮 model lem using ( H; module OnCardinal )
  open Source using ( H )

  module OnCardinal (κ : S) where

    private module Cohen = Source.OnCardinal κ using ( B; R; complement; complete; lattice; module WithReading )
    open Cohen using ( B; R; lattice; complement; complete )

    module WithReading
      (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

      private module Booleans = Cohen.WithReading reading using ( not-continuum-top )

      module AtUltrafilter (U : S → hProp ℓ) (filter : Filter B R (fst (Lattice.⊥ᴮ lattice)) U)
        (decides : (b : Pt B) → ⟨ U (fst b) ⊔ U (fst (Complement.¬ᴮ_ complement b)) ⟩) where

        private module Quotient = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter 𝒮 model lem B lattice complement complete R reading U filter decides using ( Carrier; equality-realizes; equality-reflects; inhabitant; modelsZFC; ordinaryZFC; pure-value; pure-value-agreement; structure; module Sentences )
        open Quotient public using ( structure; Carrier; inhabitant; equality-reflects; equality-realizes; modelsZFC; ordinaryZFC )
        module Model = FOL.Semantics.At structure ⊥₀ ⊥₀-rec using ( _⊨_ )

        negativeSentence : PureFormula zero
        negativeSentence = Forcing.Continuum.notContinuumSentence structure

        private
          sourceSentence : PureFormula zero
          sourceSentence = Forcing.Continuum.notContinuumSentence 𝒮

          sentence-agreement : sourceSentence ≡ negativeSentence
          sentence-agreement = refl

          from-sentences : (φ : PureFormula zero)
            → ⟨ Quotient.Sentences.Model._⊨_ [] φ ⟩ → ⟨ Model._⊨_ [] φ ⟩
          from-sentences φ = subst ⟨_⟩
            (cong (λ ι → FOL.Semantics.At._⊨_ structure ⊥₀ ι [] φ) (funExt (λ ())))

        abstract
          source-top : ⟨ Hartogs κ H ⟩ → Quotient.pure-value sourceSentence [] ≡ Lattice.⊤ᴮ lattice
          source-top = Booleans.not-continuum-top

          not-continuum-top : ⟨ Hartogs κ H ⟩
            → Quotient.Sentences.boolean-value negativeSentence [] ≡ Lattice.⊤ᴮ lattice
          not-continuum-top second = Quotient.pure-value-agreement negativeSentence []
            ∙ subst (λ φ → Quotient.pure-value φ [] ≡ Lattice.⊤ᴮ lattice) sentence-agreement (source-top second)

          models-not-continuum : ⟨ Hartogs κ H ⟩ → ⟨ Model._⊨_ [] negativeSentence ⟩
          models-not-continuum second = from-sentences negativeSentence
            (Quotient.Sentences.sentence-from-top negativeSentence (not-continuum-top second))

          not-continuum : ⟨ Hartogs κ H ⟩ → ⟨ Forcing.Continuum.Continuum structure ⇒ ⊥ {ℓ} ⟩
          not-continuum second = subst ⟨_⟩
            (Forcing.Continuum.WithConstants.not-continuum-reading structure ⊥₀ ⊥₀-rec)
            (models-not-continuum second)
