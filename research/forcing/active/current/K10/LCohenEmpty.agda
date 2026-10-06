{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K10.LCohenEmpty {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import FOL.ZFStructure using ( module hPropStructure )
open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import Forcing.BooleanAlgebra 𝒮ʟ using ( Lattice )
open import Forcing.AxiomSyntax using ( emptySentence )
open import K10.LCohenUltrafilter lem using ( lattice )
open import K10.LCohenQuotient lem using ( structure; Carrier )
open import K10.LCohenQuotientTruth lem using ( module Sentences; pure-value-agreement )
import K10.LCohenAxiomValues

open hPropStructure structure using ( _∈ˢ_ )

abstract
  empty-top : Sentences.boolean-value emptySentence [] ≡ Lattice.⊤ᴮ lattice
  empty-top = pure-value-agreement emptySentence []
    ∙ K10.LCohenAxiomValues.empty-top lem

  empty : ⟨ ∃[ e ∶ Carrier ] ∀[ x ∶ Carrier ] ¬ (x ∈ˢ e) ⟩
  empty = map₁ (λ { (e , law) → e , λ x member → lower (law x member) })
    (Sentences.sentence-from-top emptySentence empty-top)
