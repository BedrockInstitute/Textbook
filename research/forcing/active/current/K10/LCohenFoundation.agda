{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K10.LCohenFoundation {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import Forcing.BooleanAlgebra 𝒮ʟ using ( Lattice )
open import Forcing.AxiomSyntax using ( foundationSentence )
open import K10.LCohenUltrafilter lem using ( lattice )
open import K10.LCohenQuotientTruth lem using ( module Sentences; module Foundation; foundation-from-top; pure-value-agreement )
import K10.LCohenAxiomValues

abstract
  foundation-top : Sentences.boolean-value foundationSentence [] ≡ Lattice.⊤ᴮ lattice
  foundation-top = pure-value-agreement foundationSentence []
    ∙ K10.LCohenAxiomValues.foundation-top lem

  hasFoundation : Foundation.HasFoundation
  hasFoundation = foundation-from-top foundation-top
