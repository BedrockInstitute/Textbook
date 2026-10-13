{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure; stableTruth )

module Forcing.CohenBooleanNotCH {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Lattice )
open import Forcing.OrdinaryNaturals 𝒮 using ( naturalAt )
open import Forcing.HartogsSyntax 𝒮 using ( Hartogs; hartogsAt )
open import Forcing.Continuum 𝒮 using ( notContinuumSentence )
open import Forcing.RelationFibers 𝒮 using ( powerInjectionAt )
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryHartogs
import Forcing.Logic
import Forcing.FormulaCode
import Forcing.Validity
import Forcing.BooleanHartogsPreservation
import Forcing.BooleanCheckNaturals
import Forcing.CohenCompletionCCC
import Forcing.BooleanContinuum
import Forcing.CohenBooleanSeparation
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_ )

open ZFStructure 𝒮 using ( S; _∈ˢ_ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model describes using ( omega-natural; ω )
  private module HartogsNumbers = Forcing.OrdinaryHartogs.FromZFC 𝒮 model describes using ( hartogs; hartogs-law )
  private module Separated = Forcing.CohenBooleanSeparation.FromZFC 𝒮 model describes using ( module Checks; module OnCardinal )
  open Separated public using ( module Checks )

  ω : S
  ω = Naturals.ω

  H : S
  H = HartogsNumbers.hartogs ω

  module OnCardinal (κ : S) where

    private module Source = Separated.OnCardinal κ using ( module Family; module Graph; module WithConstants )
    open Source public using ( module Family; module Graph )
    module Algebra = Family.Weighted.Completion.Algebra using ( complement; complete; lattice )
    open Family using ( B; R; z; b; hb )
    open Family.Weighted using ( below-top )

    module WithReading
      (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))) where

      module WithConstants {λℓ} (K : Type λℓ) (ν : K → Σ[ t ∶ S ] ⟨ Name B t ⟩♯) where

        private module Injection = Source.WithConstants K ν using ( power-injection; module Compiled )
        private module Natural = Forcing.BooleanCheckNaturals.FromZFC.AtAlgebra.WithBase.WithConstants 𝒮 model describes B Algebra.lattice Algebra.complement Algebra.complete R reading b hb K ν using ( check-natural; module Compiled )
        private module Preserved = Forcing.BooleanHartogsPreservation.FromZFC.AtAlgebra.WithBase.WithConstants 𝒮 model describes B Algebra.lattice Algebra.complement Algebra.complete R reading b hb K ν using ( first-hartogs; second-hartogs; module Compiled )
        private module Continuum = Forcing.BooleanContinuum.FromZFC.AtAlgebra.WithConstants 𝒮 model describes B Algebra.lattice Algebra.complement Algebra.complete R reading K ν using ( not-continuum; module Compiled )
        module Compiled = Continuum.Compiled using ( Forces )
        open Compiled using ( Forces )

        Named : ∀ {n} → Vec S n → Type (ℓ-suc ℓ)
        Named {n} γ = (i : Fin n) → ⟨ Name B (lookup i γ) ⟩♯

        abstract
          not-continuum-at : ∀ {n} (W F J G : Fin n) (γ : Vec S n) → Named γ
            → (p : S) → ⟨ Positive B z p ⟩♯ → ⟨ Hartogs κ H ⟩♯
            → lookup W γ ≡ Checks.check b ω → lookup F γ ≡ Checks.check b H
            → lookup J γ ≡ Checks.check b κ → lookup G γ ≡ Graph.graph-name
            → ⟨ Forces notContinuumSentence [] p ⟩♯
          not-continuum-at W F J G γ named p positive second atW atF atJ atG =
            Continuum.not-continuum W F J γ named p positive
              (Natural.check-natural W γ named ω p Naturals.omega-natural atW (below-top p positive))
              (Preserved.first-hartogs F W γ named ω H p Naturals.omega-natural
                (HartogsNumbers.hartogs-law ω) atF atW (below-top p positive)
                (Forcing.CohenCompletionCCC.FromZFC.OnCardinal.countable-chain-condition 𝒮 model describes κ))
              (Preserved.second-hartogs J F γ named ω H κ p Naturals.omega-natural
                (HartogsNumbers.hartogs-law ω) second atJ atF (below-top p positive)
                (Forcing.CohenCompletionCCC.FromZFC.OnCardinal.countable-chain-condition 𝒮 model describes κ))
              (Injection.power-injection J W G γ named p atJ atW atG positive)

        private
          environment : Vec S 4
          environment = Checks.check b ω ∷ Checks.check b H ∷ Checks.check b κ ∷ Graph.graph-name ∷ []

          environment-valid : Named environment
          environment-valid zero = Checks.check-name B b ω hb
          environment-valid (suc zero) = Checks.check-name B b H hb
          environment-valid (suc (suc zero)) = Checks.check-name B b κ hb
          environment-valid (suc (suc (suc zero))) = Graph.graph-valid

        abstract
          not-continuum : ⟨ Hartogs κ H ⟩♯ → (p : S) → ⟨ Positive B z p ⟩♯
            → ⟨ Forces notContinuumSentence [] p ⟩♯
          not-continuum second p positive = not-continuum-at zero (suc zero) (suc (suc zero))
            (suc (suc (suc zero))) environment environment-valid p positive second refl refl refl refl

      noName : ⊥₀ → Forcing.Logic.ValidName 𝒮 B
      noName ()

      private module Pure = WithConstants ⊥₀ noName using ( not-continuum )

      abstract
        valid : ⟨ Hartogs κ H ⟩♯
          → Forcing.Validity.AtOrder.Valid 𝒮 B R (fst (Lattice.⊥ᴮ Algebra.lattice)) notContinuumSentence
        valid second p positive = subst (λ ι → ⟨ Forcing.FormulaCode.Parameters.WithConstants.Forces 𝒮 B R z ⊥₀ ι notContinuumSentence [] p ⟩♯)
          (funExt λ ()) (Pure.not-continuum second p positive)
