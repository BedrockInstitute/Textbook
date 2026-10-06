{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K10.LCohenReplacement {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import Forcing.BooleanAlgebra 𝒮ʟ using ( Lattice )
open import Forcing.AxiomSyntax using ( PureFormula; replacementCore; close )
open import K10.LCohenUltrafilter lem using ( lattice )
open import K10.LCohenQuotientTruth lem using ( module Sentences; pure-value-agreement )
import K10.LCohenAxiomValues

abstract
  replacement-top : ∀ {n} (φ : PureFormula (2 + n))
    → Sentences.boolean-value (close (replacementCore φ)) [] ≡ Lattice.⊤ᴮ lattice
  replacement-top φ = pure-value-agreement (close (replacementCore φ)) []
    ∙ K10.LCohenAxiomValues.replacement-top lem φ

  modelsReplacement : ∀ {n} (φ : PureFormula (2 + n))
    → ⟨ Sentences.Model._⊨_ [] (close (replacementCore φ)) ⟩
  modelsReplacement φ = Sentences.sentence-from-top (close (replacementCore φ)) (replacement-top φ)
