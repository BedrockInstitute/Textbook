{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K10.LCohenExtensionality {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import FOL.ZFStructure using ( module hPropStructure )
open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import Forcing.BooleanAlgebra 𝒮ʟ using ( Lattice )
open import Forcing.AxiomSyntax using ( extensionalitySentence )
open import K10.LCohenUltrafilter lem using ( lattice )
open import K10.LCohenQuotient lem using ( structure; Carrier; equality-reflects )
open import K10.LCohenQuotientTruth lem using ( module Sentences; pure-value-agreement )
import K10.LCohenAxiomValues

open hPropStructure structure using ( _∈ˢ_ )

abstract
  extensionality-top : Sentences.boolean-value extensionalitySentence [] ≡ Lattice.⊤ᴮ lattice
  extensionality-top = pure-value-agreement extensionalitySentence []
    ∙ K10.LCohenAxiomValues.extensionality-top lem

  extensional : (x y : Carrier) → ((v : Carrier) → (v ∈ˢ x) ≡ (v ∈ˢ y)) → x ≡ y
  extensional x y same = equality-reflects x y
    (Sentences.sentence-from-top extensionalitySentence extensionality-top x y
      (λ v → subst ⟨_⟩ (same v) , subst ⟨_⟩ (sym (same v))))
