{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K10.LCohenAxiomValues {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import FOL.ZFStructure using ( module hPropStructure )
open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import FOL.Semantics 𝒮ʟ using ( _^_ )
open import Forcing.OrdinaryTheory 𝒮ʟ using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮ʟ using ( Pt; CodedComplete; Lattice )
open import Forcing.AxiomSyntax
  using ( PureFormula; ZFCAxiom; zfcSentence; choiceSentence; foundationSentence; extensionalitySentence; emptySentence; pairingSentence; unionSentence; powerSentence; infinitySentence; separationCore; collectionCore; replacementCore; close )
open import K10.LCohenUltrafilter lem
  using ( B; R; lattice; complement; order-reading )
import K10.LOrdinaryZFC
import K10.LCohenCompletion
import Forcing.BooleanAxiomValues

open hPropStructure 𝒮ʟ using ( S )

private
  model : OrdinaryZFC
  model = K10.LOrdinaryZFC.ordinaryZFC lem

  complete : CodedComplete B lattice
  complete = K10.LCohenCompletion.complete lem

boolean-value : ∀ {n} → PureFormula n → S ^ n → Pt B
boolean-value = Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.value
  𝒮ʟ model lem B lattice complement complete R order-reading

abstract
  foundation-top : boolean-value foundationSentence [] ≡ Lattice.⊤ᴮ lattice
  foundation-top = Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.foundation-top
    𝒮ʟ model lem B lattice complement complete R order-reading

  extensionality-top : boolean-value extensionalitySentence [] ≡ Lattice.⊤ᴮ lattice
  extensionality-top = Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.extensionality-top
    𝒮ʟ model lem B lattice complement complete R order-reading

  empty-top : boolean-value emptySentence [] ≡ Lattice.⊤ᴮ lattice
  empty-top = Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.empty-top
    𝒮ʟ model lem B lattice complement complete R order-reading

  pairing-top : boolean-value pairingSentence [] ≡ Lattice.⊤ᴮ lattice
  pairing-top = Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.pairing-top
    𝒮ʟ model lem B lattice complement complete R order-reading

  union-top : boolean-value unionSentence [] ≡ Lattice.⊤ᴮ lattice
  union-top = Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.union-top
    𝒮ʟ model lem B lattice complement complete R order-reading

  separation-top : ∀ {n} (φ : PureFormula (suc n))
    → boolean-value (close (separationCore φ)) [] ≡ Lattice.⊤ᴮ lattice
  separation-top φ = Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.separation-top
    𝒮ʟ model lem B lattice complement complete R order-reading φ

  power-top : boolean-value powerSentence [] ≡ Lattice.⊤ᴮ lattice
  power-top = Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.power-top
    𝒮ʟ model lem B lattice complement complete R order-reading

  infinity-top : boolean-value infinitySentence [] ≡ Lattice.⊤ᴮ lattice
  infinity-top = Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.infinity-top
    𝒮ʟ model lem B lattice complement complete R order-reading

  collection-top : ∀ {n} (φ : PureFormula (2 + n))
    → boolean-value (close (collectionCore φ)) [] ≡ Lattice.⊤ᴮ lattice
  collection-top φ = Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.collection-top
    𝒮ʟ model lem B lattice complement complete R order-reading φ

  replacement-top : ∀ {n} (φ : PureFormula (2 + n))
    → boolean-value (close (replacementCore φ)) [] ≡ Lattice.⊤ᴮ lattice
  replacement-top φ = Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.replacement-top
    𝒮ʟ model lem B lattice complement complete R order-reading φ

  choice-top : boolean-value choiceSentence [] ≡ Lattice.⊤ᴮ lattice
  choice-top = Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.choice-top
    𝒮ʟ model lem B lattice complement complete R order-reading

  zfc-top : (axiom : ZFCAxiom) → boolean-value (zfcSentence axiom) [] ≡ Lattice.⊤ᴮ lattice
  zfc-top axiom = Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.zfc-top
    𝒮ʟ model lem B lattice complement complete R order-reading axiom
