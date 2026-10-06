{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K10.LCohenInfinity {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import Forcing.BooleanAlgebra 𝒮ʟ using ( Lattice )
open import Forcing.AxiomSyntax using ( infinitySentence )
open import K10.LCohenUltrafilter lem using ( lattice )
open import K10.LCohenQuotientTruth lem using ( module Sentences; pure-value-agreement )
import K10.LCohenAxiomValues

abstract
  infinity-top : Sentences.boolean-value infinitySentence [] ≡ Lattice.⊤ᴮ lattice
  infinity-top = pure-value-agreement infinitySentence []
    ∙ K10.LCohenAxiomValues.infinity-top lem

  modelsInfinity : ⟨ Sentences.Model._⊨_ [] infinitySentence ⟩
  modelsInfinity = Sentences.sentence-from-top infinitySentence infinity-top
