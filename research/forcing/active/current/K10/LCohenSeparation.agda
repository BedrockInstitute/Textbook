{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K10.LCohenSeparation {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import Forcing.BooleanAlgebra 𝒮ʟ using ( Lattice )
open import Forcing.AxiomSyntax using ( PureFormula; separationCore; close )
open import K10.LCohenUltrafilter lem using ( lattice )
open import K10.LCohenQuotientTruth lem using ( module Sentences; pure-value-agreement )
import K10.LCohenAxiomValues

abstract
  separation-top : ∀ {n} (φ : PureFormula (suc n))
    → Sentences.boolean-value (close (separationCore φ)) [] ≡ Lattice.⊤ᴮ lattice
  separation-top φ = pure-value-agreement (close (separationCore φ)) []
    ∙ K10.LCohenAxiomValues.separation-top lem φ

  modelsSeparation : ∀ {n} (φ : PureFormula (suc n))
    → ⟨ Sentences.Model._⊨_ [] (close (separationCore φ)) ⟩
  modelsSeparation φ = Sentences.sentence-from-top (close (separationCore φ)) (separation-top φ)
