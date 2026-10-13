{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure; stableTruth )

module Forcing.BooleanHartogsBounds {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( ¬̇_ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.FunctionSyntax 𝒮 using ( cardinalLEAt )
open import Forcing.HartogsSyntax 𝒮 using ( Hartogs )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
open import Forcing.ChainCondition 𝒮 using ( CountableChainCondition )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Lattice; Complement; CodedComplete )
import Forcing.SetFunctions
import Forcing.BooleanCardinalBound
import Forcing.HartogsProductObstructions
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_ )

open ZFStructure 𝒮 using ( S; _∈ˢ_ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Functions = Forcing.SetFunctions.FromZFC 𝒮 model describes using ( inclusion )
  private module Obstructions = Forcing.HartogsProductObstructions.FromZFC 𝒮 model describes using ( module OnNaturals )
  module Bounds = Forcing.BooleanCardinalBound.FromZFC 𝒮 model describes using ( module AtAlgebra; module Checks )
  module Checks = Bounds.Checks using ( check; check-name )

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L)
    (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))) where

    private
      z : S
      z = fst (Lattice.⊥ᴮ L)

    module WithBase (b : S) (hb : ⟨ b ∈ˢ B ⟩♯) where

      module WithConstants {κ} (K : Type κ) (ν : K → Σ[ t ∶ S ] ⟨ Name B t ⟩♯) where

        private module Bound = Bounds.AtAlgebra.WithBase.WithConstants B L Cm Kc R reading b hb K ν using ( non-cardinality-forcing; module Compiled )
        module Compiled = Bound.Compiled using ( Forces )
        open Compiled using ( Forces )

        Named : ∀ {n} → Vec S n → Type (ℓ-suc ℓ)
        Named {n} γ = (i : Fin n) → ⟨ Name B (lookup i γ) ⟩♯

        abstract
          first-hartogs-exclusion : ∀ {n} (A D : Fin n) (γ : Vec S n) → Named γ
            → (ω H p : S) → ⟨ NaturalNumbers ω ⟩♯ → ⟨ Hartogs H ω ⟩♯
            → lookup A γ ≡ Checks.check b H → lookup D γ ≡ Checks.check b ω
            → ⟨ Below B R z p b ⟩♯ → ⟨ CountableChainCondition ω B R z ⟩♯
            → ⟨ Forces (¬̇ cardinalLEAt A D) γ p ⟩♯
          first-hartogs-exclusion A D γ named ω H p natural hartogs atA atD below chain =
            Bound.non-cardinality-forcing A D γ named H ω p ω ω atA atD below chain
              (Functions.inclusion ω ω (λ x hx → hx))
              (Obstructions.OnNaturals.first-hartogs-exclusion ω natural H hartogs)

          second-hartogs-exclusion : ∀ {n} (A D : Fin n) (γ : Vec S n) → Named γ
            → (ω H J p : S) → ⟨ NaturalNumbers ω ⟩♯ → ⟨ Hartogs H ω ⟩♯ → ⟨ Hartogs J H ⟩♯
            → lookup A γ ≡ Checks.check b J → lookup D γ ≡ Checks.check b H
            → ⟨ Below B R z p b ⟩♯ → ⟨ CountableChainCondition ω B R z ⟩♯
            → ⟨ Forces (¬̇ cardinalLEAt A D) γ p ⟩♯
          second-hartogs-exclusion A D γ named ω H J p natural first second atA atD below chain =
            Bound.non-cardinality-forcing A D γ named J H p ω H atA atD below chain
              (Functions.inclusion H H (λ x hx → hx))
              (Obstructions.OnNaturals.second-hartogs-exclusion ω natural H J first second)
