{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.CohenBooleanNotCH {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice )
open import Forcing.AxiomSyntax using ( PureFormula )
open import Forcing.OrdinaryNaturals 𝒮 using ( naturalAt )
open import Forcing.HartogsSyntax 𝒮 using ( Hartogs; hartogsAt )
open import Forcing.Continuum 𝒮 using ( notContinuumSentence )
open import Forcing.RelationFibers 𝒮 using ( powerInjectionAt )
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryHartogs
import Forcing.BooleanHartogsPreservation
import Forcing.BooleanCheckNaturals
import Forcing.BooleanValidity
import Forcing.BooleanAxiomValues
import Forcing.FormulaValueInterpretation
import Forcing.CohenCompletionCCC
import Forcing.BooleanContinuum
import Forcing.PureBooleanValidity
import Forcing.CohenBooleanSeparation

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional; hasPair; hasPower; hasSeparation; hasUnion )
  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model using ( omega-natural; ω )
  private module HartogsNumbers = Forcing.OrdinaryHartogs.FromZFC 𝒮 model lem using ( hartogs; hartogs-law )
  private module Separated = Forcing.CohenBooleanSeparation.FromZFC 𝒮 model lem using ( module Checks; module OnCardinal )
  private module Validity = Forcing.BooleanValidity.WithOperations 𝒮 equality-reflects equality-realizes Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower
  module Checks = Separated.Checks using ( check; check-name )

  ω : S
  ω = Naturals.ω

  H : S
  H = HartogsNumbers.hartogs ω

  module OnCardinal (κ : S) where

    private module Source = Separated.OnCardinal κ using ( module Family; module Graph; module WithConstants )
    module Family = Source.Family using ( module Density; module Weighted )
    module Graph = Source.Graph using ( graph-name; graph-valid )
    module Algebra = Family.Weighted.Completion.Algebra using ( complement; complete; lattice )
    open Family.Density using ( B; R; z )
    open Family.Weighted using ( b; hb; below-top )

    module WithReading
      (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

      module WithConstants {λℓ} (K : Type λℓ) (ν : K → Σ[ t ∶ S ] ⟨ Name B t ⟩) where

        private module Injection = Source.WithConstants K ν using ( power-injection; module Compiled )
        private module Natural = Forcing.BooleanCheckNaturals.FromZFC.AtAlgebra.WithBase.WithConstants 𝒮 model lem B Algebra.lattice Algebra.complement Algebra.complete R reading b hb K ν using ( check-natural; module Compiled )
        private module Preserved = Forcing.BooleanHartogsPreservation.FromZFC.AtAlgebra.WithBase.WithConstants 𝒮 model lem B Algebra.lattice Algebra.complement Algebra.complete R reading b hb K ν using ( first-hartogs; second-hartogs; module Compiled )
        private module Continuum = Forcing.BooleanContinuum.FromZFC.AtAlgebra.WithConstants 𝒮 model lem B Algebra.lattice Algebra.complement Algebra.complete R reading K ν using ( not-continuum; module Compiled )
        module Compiled = Continuum.Compiled using ( Forces )
        open Compiled using ( Forces )

        Named : ∀ {n} → Vec S n → Type ℓ
        Named {n} γ = (i : Fin n) → ⟨ Name B (lookup i γ) ⟩

        private
          from-natural : ∀ {n} (φ : Formula K n) (γ : Vec S n) (p : S)
            → ⟨ Natural.Compiled.Forces φ γ p ⟩ → ⟨ Forces φ γ p ⟩
          from-natural φ γ p = id

          from-preserved : ∀ {n} (φ : Formula K n) (γ : Vec S n) (p : S)
            → ⟨ Preserved.Compiled.Forces φ γ p ⟩ → ⟨ Forces φ γ p ⟩
          from-preserved φ γ p = id

          from-injection : ∀ {n} (φ : Formula K n) (γ : Vec S n) (p : S)
            → ⟨ Injection.Compiled.Forces φ γ p ⟩ → ⟨ Forces φ γ p ⟩
          from-injection φ γ p = id

        abstract
          not-continuum-at : ∀ {n} (W F J G : Fin n) (γ : Vec S n) → Named γ
            → (p : S) → ⟨ Positive B z p ⟩ → ⟨ Hartogs κ H ⟩
            → lookup W γ ≡ Checks.check b ω → lookup F γ ≡ Checks.check b H
            → lookup J γ ≡ Checks.check b κ → lookup G γ ≡ Graph.graph-name
            → ⟨ Forces notContinuumSentence [] p ⟩
          not-continuum-at W F J G γ named p positive second atW atF atJ atG =
            Continuum.not-continuum W F J γ named p positive
              (from-natural (naturalAt W) γ p
                (Natural.check-natural W γ named ω p Naturals.omega-natural atW (below-top p positive)))
              (from-preserved (hartogsAt F W) γ p
                (Preserved.first-hartogs F W γ named ω H p Naturals.omega-natural
                  (HartogsNumbers.hartogs-law ω) atF atW (below-top p positive)
                  (Forcing.CohenCompletionCCC.FromZFC.OnCardinal.countable-chain-condition 𝒮 model lem κ)))
              (from-preserved (hartogsAt J F) γ p
                (Preserved.second-hartogs J F γ named ω H κ p Naturals.omega-natural
                  (HartogsNumbers.hartogs-law ω) second atJ atF (below-top p positive)
                  (Forcing.CohenCompletionCCC.FromZFC.OnCardinal.countable-chain-condition 𝒮 model lem κ)))
              (from-injection (powerInjectionAt J W) γ p
                (Injection.power-injection J W G γ named p atJ atW atG positive))

        private
          environment : Vec S 4
          environment = Checks.check b ω ∷ Checks.check b H ∷ Checks.check b κ ∷ Graph.graph-name ∷ []

          environment-valid : Named environment
          environment-valid zero = Checks.check-name B b ω hb
          environment-valid (suc zero) = Checks.check-name B b H hb
          environment-valid (suc (suc zero)) = Checks.check-name B b κ hb
          environment-valid (suc (suc (suc zero))) = Graph.graph-valid

        abstract
          not-continuum : ⟨ Hartogs κ H ⟩ → (p : S) → ⟨ Positive B z p ⟩
            → ⟨ Forces notContinuumSentence [] p ⟩
          not-continuum second p positive = not-continuum-at zero (suc zero) (suc (suc zero))
            (suc (suc (suc zero))) environment environment-valid p positive second refl refl refl refl

      private
        empty-name : ⊥₀ → Σ[ t ∶ S ] ⟨ Name B t ⟩
        empty-name ()

      private module Pure = WithConstants ⊥₀ empty-name using ( not-continuum )
      value : ∀ {n} → PureFormula n → Vec S n → Pt B
      value = Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.value 𝒮 model lem B Algebra.lattice Algebra.complement Algebra.complete R reading

      abstract
        not-continuum-top : ⟨ Hartogs κ H ⟩
          → value notContinuumSentence [] ≡ Lattice.⊤ᴮ Algebra.lattice
        not-continuum-top second = Forcing.PureBooleanValidity.FromZFC.AtAlgebra.WithNames.top-if-forced
          𝒮 model lem B Algebra.lattice Algebra.complement Algebra.complete R reading empty-name
          notContinuumSentence [] (λ ()) (Pure.not-continuum second)
