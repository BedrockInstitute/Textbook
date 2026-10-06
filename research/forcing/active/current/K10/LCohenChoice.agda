{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K10.LCohenChoice {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import Forcing.BooleanAlgebra 𝒮ʟ using ( Lattice )
open import Forcing.AxiomSyntax using ( choiceSentence )
open import K10.LCohenUltrafilter lem using ( lattice )
open import K10.LCohenQuotientTruth lem using ( module Sentences; pure-value-agreement )
import K10.LCohenAxiomValues

abstract
  choice-top : Sentences.boolean-value choiceSentence [] ≡ Lattice.⊤ᴮ lattice
  choice-top = pure-value-agreement choiceSentence []
    ∙ K10.LCohenAxiomValues.choice-top lem

  modelsChoice : ⟨ Sentences.Model._⊨_ [] choiceSentence ⟩
  modelsChoice = Sentences.sentence-from-top choiceSentence choice-top
