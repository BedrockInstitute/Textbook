{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K10.LCohenPairing {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import Forcing.BooleanAlgebra 𝒮ʟ using ( Lattice )
open import Forcing.AxiomSyntax using ( pairingSentence )
open import K10.LCohenUltrafilter lem using ( lattice )
open import K10.LCohenQuotientTruth lem using ( module Sentences; pure-value-agreement )
import K10.LCohenAxiomValues

abstract
  pairing-top : Sentences.boolean-value pairingSentence [] ≡ Lattice.⊤ᴮ lattice
  pairing-top = pure-value-agreement pairingSentence []
    ∙ K10.LCohenAxiomValues.pairing-top lem

  modelsPairing : ⟨ Sentences.Model._⊨_ [] pairingSentence ⟩
  modelsPairing = Sentences.sentence-from-top pairingSentence pairing-top
