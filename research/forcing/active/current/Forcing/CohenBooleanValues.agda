{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CohenBooleanValues {ℓ} (𝒮 : ZFStructure ℓ) where

open import FOL.ZFStructure using ( module hPropStructure )
open import FOL.Semantics 𝒮 using ( _^_ )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; CodedComplete )
open import Forcing.AxiomSyntax using ( PureFormula )
open import Forcing.HartogsSyntax 𝒮 using ( Hartogs )
open import Forcing.Continuum 𝒮 using ( notContinuumSentence )
import Forcing.CohenCompletion
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryHartogs
import Forcing.BooleanAxiomValues
import Forcing.CohenBooleanNotCH

open hPropStructure 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  ω : S
  ω = Forcing.OrdinaryNaturals.FromZFC.ω 𝒮 model

  H : S
  H = Forcing.OrdinaryHartogs.FromZFC.hartogs 𝒮 model lem ω

  module OnCardinal (κ : S) where

    B : S
    B = Forcing.CohenCompletion.FromZFC.OnCardinal.B 𝒮 model lem κ

    R : S
    R = Forcing.CohenCompletion.FromZFC.OnCardinal.R 𝒮 model lem κ

    lattice : Lattice B
    lattice = Forcing.CohenCompletion.FromZFC.OnCardinal.lattice 𝒮 model lem κ

    complement : Complement B lattice
    complement = Forcing.CohenCompletion.FromZFC.OnCardinal.complement 𝒮 model lem κ

    complete : CodedComplete B lattice
    complete = Forcing.CohenCompletion.FromZFC.OnCardinal.complete 𝒮 model lem κ

    module WithReading
      (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

      value : ∀ {n} → PureFormula n → S ^ n → Pt B
      value = Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.value
        𝒮 model lem B lattice complement complete R reading

      abstract
        not-continuum-top : ⟨ Hartogs κ H ⟩
          → value notContinuumSentence [] ≡ Lattice.⊤ᴮ lattice
        not-continuum-top second =
          Forcing.CohenBooleanNotCH.FromZFC.OnCardinal.WithReading.not-continuum-top
            𝒮 model lem κ reading second
