{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure; stableTruth )

module Forcing.CohenBooleanValues {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; CodedComplete )
open import Forcing.AxiomSyntax using ( PureFormula )
open import Forcing.HartogsSyntax 𝒮 using ( Hartogs )
open import Forcing.Continuum 𝒮 using ( notContinuumSentence )
open import Forcing.Doctrine.Frame using ( Env )
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryHartogs
import Forcing.Logic
import Forcing.FormulaCode
import Forcing.Validity
import Forcing.Values.Boolean
import Forcing.CohenCompletion
import Forcing.CohenBooleanNotCH
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_ )

open ZFStructure 𝒮 using ( S; _∈ˢ_ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasPair; hasPower; hasSeparation; hasUnion )
  private module Booleans = Forcing.Values.Boolean.WithOperations 𝒮 (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model) Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( module AtAlgebra )

  ω : S
  ω = Forcing.OrdinaryNaturals.FromZFC.ω 𝒮 model describes

  H : S
  H = Forcing.OrdinaryHartogs.FromZFC.hartogs 𝒮 model describes ω

  module OnCardinal (κ : S) where

    B : S
    B = Forcing.CohenCompletion.FromZFC.OnCardinal.B 𝒮 model describes κ

    R : S
    R = Forcing.CohenCompletion.FromZFC.OnCardinal.R 𝒮 model describes κ

    lattice : Lattice B
    lattice = Forcing.CohenCompletion.FromZFC.OnCardinal.lattice 𝒮 model describes κ

    complement : Complement B lattice
    complement = Forcing.CohenCompletion.FromZFC.OnCardinal.complement 𝒮 model describes κ

    complete : CodedComplete B lattice
    complete = Forcing.CohenCompletion.FromZFC.OnCardinal.complete 𝒮 model describes κ

    module WithReading
      (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))) where

      noName : ⊥₀ → Forcing.Logic.ValidName 𝒮 B
      noName ()

      private module Sentences = Booleans.AtAlgebra.WithConstants B lattice complement complete R reading ⊥₀ noName using ( value; ⟦_⟧ᴾ; validity-reading; module G )

      ε : Env noName 0
      ε = Sentences.G.V.ε

      value : ∀ {n} → PureFormula n → Env noName n → Pt B
      value φ = Sentences.value Sentences.⟦ φ ⟧ᴾ

      abstract
        valid : ⟨ Hartogs κ H ⟩♯ → Forcing.Validity.AtOrder.Valid 𝒮 B R (fst (Lattice.⊥ᴮ lattice)) notContinuumSentence
        valid = Forcing.CohenBooleanNotCH.FromZFC.OnCardinal.WithReading.valid 𝒮 model describes κ reading

        not-continuum-top : ⟨ Hartogs κ H ⟩♯ → value notContinuumSentence ε ≡ Lattice.⊤ᴮ lattice
        not-continuum-top second = snd (Sentences.validity-reading notContinuumSentence ε) λ c →
          subst (λ ι → ⟨ Forcing.FormulaCode.Parameters.WithConstants.Forces 𝒮 B R (fst (Lattice.⊥ᴮ lattice)) ⊥₀ ι notContinuumSentence [] (fst c) ⟩♯)
            (funExt λ ()) (valid second (fst c) (snd c))
