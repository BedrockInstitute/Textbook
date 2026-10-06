{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K10.LCohenCollection {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import Forcing.BooleanAlgebra 𝒮ʟ using ( Lattice )
open import Forcing.AxiomSyntax using ( PureFormula; collectionCore; close )
open import K10.LCohenUltrafilter lem using ( lattice )
open import K10.LCohenQuotientTruth lem using ( module Sentences; pure-value-agreement )
import K10.LCohenAxiomValues

abstract
  collection-top : ∀ {n} (φ : PureFormula (2 + n))
    → Sentences.boolean-value (close (collectionCore φ)) [] ≡ Lattice.⊤ᴮ lattice
  collection-top φ = pure-value-agreement (close (collectionCore φ)) []
    ∙ K10.LCohenAxiomValues.collection-top lem φ

  modelsCollection : ∀ {n} (φ : PureFormula (2 + n))
    → ⟨ Sentences.Model._⊨_ [] (close (collectionCore φ)) ⟩
  modelsCollection φ = Sentences.sentence-from-top (close (collectionCore φ)) (collection-top φ)
