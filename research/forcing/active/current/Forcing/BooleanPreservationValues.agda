{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.BooleanPreservationValues {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.HartogsSyntax 𝒮 using ( Hartogs; hartogsAt )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers; naturalAt )
open import Forcing.ChainCondition 𝒮 using ( CountableChainCondition )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Lattice; Complement; CodedComplete )
import Forcing.OrdinaryOperations
import Forcing.BooleanValidity
import Forcing.BooleanHartogsPreservation
import Forcing.BooleanCheckNaturals

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional; hasPair; hasPower; hasSeparation; hasUnion )
  private module Validity = Forcing.BooleanValidity.WithOperations 𝒮 equality-reflects equality-realizes Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( module AtAlgebra )
  private module Preservations = Forcing.BooleanHartogsPreservation.FromZFC 𝒮 model lem using ( module AtAlgebra; module Checks )
  module Checks = Preservations.Checks using ( check; check-name )

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L)
    (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    top : S
    top = fst (Lattice.⊤ᴮ L)

    top-member : ⟨ top ∈ˢ B ⟩
    top-member = snd (Lattice.⊤ᴮ L)

    private
      z : S
      z = fst (Lattice.⊥ᴮ L)

      below-top : (p : S) → ⟨ Positive B z p ⟩ → ⟨ Below B R z p top ⟩
      below-top p positive = fst positive , snd positive , subst ⟨_⟩ (sym (reading p top))
        (fst positive , top-member , Lattice.⊤-greatest L (p , fst positive))

    module WithConstants {κ} (K : Type κ) (ν : K → Σ[ t ∶ S ] ⟨ Name B t ⟩) where

      private module Preserved = Preservations.AtAlgebra.WithBase.WithConstants B L Cm Kc R reading top top-member K ν using ( module Compiled; first-hartogs; second-hartogs )
      private module Naturals = Forcing.BooleanCheckNaturals.FromZFC.AtAlgebra.WithBase.WithConstants 𝒮 model lem B L Cm Kc R reading top top-member K ν using ( module Compiled; check-natural )
      private module Valid = Validity.AtAlgebra.WithConstants lem B L Cm Kc R reading K (λ c → fst (ν c)) (λ c → snd (ν c)) using ( top-if-forced; module Values )
      module Compiled = Preserved.Compiled using ( Forces )
      module Values = Valid.Values using ( value; module Formulas )
      open Compiled using ( Forces )
      open Values.Formulas using ( Named )

      private
        top-from-forcing : ∀ {n} (φ : Formula K n) (γ : Vec S n) → Named γ
          → ((p : S) → ⟨ Positive B z p ⟩ → ⟨ Forces φ γ p ⟩)
          → Values.value φ γ ≡ Lattice.⊤ᴮ L
        top-from-forcing φ γ named forced = Valid.top-if-forced φ γ named forced

        from-natural : ∀ {n} (φ : Formula K n) (γ : Vec S n) (p : S)
          → ⟨ Naturals.Compiled.Forces φ γ p ⟩ → ⟨ Forces φ γ p ⟩
        from-natural φ γ p = id

      abstract
        natural-value : ∀ {n} (A : Fin n) (γ : Vec S n) → Named γ → (ω : S)
          → ⟨ NaturalNumbers ω ⟩ → lookup A γ ≡ Checks.check top ω
          → Values.value (naturalAt A) γ ≡ Lattice.⊤ᴮ L
        natural-value A γ named ω natural atW = top-from-forcing (naturalAt A) γ named
          (λ p positive → from-natural (naturalAt A) γ p
            (Naturals.check-natural A γ named ω p natural atW (below-top p positive)))

        first-hartogs-value : ∀ {n} (A D : Fin n) (γ : Vec S n) → Named γ → (ω H : S)
          → ⟨ NaturalNumbers ω ⟩ → ⟨ Hartogs H ω ⟩
          → lookup A γ ≡ Checks.check top H → lookup D γ ≡ Checks.check top ω
          → ⟨ CountableChainCondition ω B R z ⟩
          → Values.value (hartogsAt A D) γ ≡ Lattice.⊤ᴮ L
        first-hartogs-value A D γ named ω H natural first atH atW chain =
          top-from-forcing (hartogsAt A D) γ named
            (λ p positive → Preserved.first-hartogs A D γ named ω H p natural first atH atW
              (below-top p positive) chain)

        second-hartogs-value : ∀ {n} (A D : Fin n) (γ : Vec S n) → Named γ → (ω H J : S)
          → ⟨ NaturalNumbers ω ⟩ → ⟨ Hartogs H ω ⟩ → ⟨ Hartogs J H ⟩
          → lookup A γ ≡ Checks.check top J → lookup D γ ≡ Checks.check top H
          → ⟨ CountableChainCondition ω B R z ⟩
          → Values.value (hartogsAt A D) γ ≡ Lattice.⊤ᴮ L
        second-hartogs-value A D γ named ω H J natural first second atJ atH chain =
          top-from-forcing (hartogsAt A D) γ named
            (λ p positive → Preserved.second-hartogs A D γ named ω H J p natural first second atJ atH
              (below-top p positive) chain)
