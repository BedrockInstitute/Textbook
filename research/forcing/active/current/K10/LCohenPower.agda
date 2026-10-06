{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K10.LCohenPower {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import Forcing.BooleanAlgebra 𝒮ʟ using ( Lattice )
open import Forcing.AxiomSyntax using ( powerSentence )
open import K10.LCohenUltrafilter lem using ( lattice )
open import K10.LCohenQuotientTruth lem using ( module Sentences; pure-value-agreement )
import K10.LCohenAxiomValues

abstract
  power-top : Sentences.boolean-value powerSentence [] ≡ Lattice.⊤ᴮ lattice
  power-top = pure-value-agreement powerSentence []
    ∙ K10.LCohenAxiomValues.power-top lem

  modelsPower : ⟨ Sentences.Model._⊨_ [] powerSentence ⟩
  modelsPower = Sentences.sentence-from-top powerSentence power-top
