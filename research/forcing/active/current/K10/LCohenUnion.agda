{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K10.LCohenUnion {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import Forcing.BooleanAlgebra 𝒮ʟ using ( Lattice )
open import Forcing.AxiomSyntax using ( unionSentence )
open import K10.LCohenUltrafilter lem using ( lattice )
open import K10.LCohenQuotientTruth lem using ( module Sentences; pure-value-agreement )
import K10.LCohenAxiomValues

abstract
  union-top : Sentences.boolean-value unionSentence [] ≡ Lattice.⊤ᴮ lattice
  union-top = pure-value-agreement unionSentence []
    ∙ K10.LCohenAxiomValues.union-top lem

  modelsUnion : ⟨ Sentences.Model._⊨_ [] unionSentence ⟩
  modelsUnion = Sentences.sentence-from-top unionSentence union-top
