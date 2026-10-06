{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K15.SemanticIndependence {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import FOL.ZFStructure using ( ZFStructureₕ )
open import FOL.Syntax using ( _⇒̇_; ⊥̇ )
open import Forcing.AxiomSyntax using ( Sentence )
open import L.Constructible {ℓ} using ( 𝒮ʟ )
import FOL.Semantics
import Forcing.OrdinaryTheory
import Forcing.Continuum
import Forcing.OmegaContinuum
import K14.LCohenModel
import K14.LCohenContinuum
import K15.LContinuum

CH : Sentence
CH = Forcing.Continuum.continuumSentence 𝒮ʟ

GCHω : Sentence
GCHω = Forcing.OmegaContinuum.omegaContinuumSentence 𝒮ʟ

record OrdinaryModel (φ : Sentence) : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    structure : ZFStructureₕ (ℓ-suc ℓ)
    zfc : Forcing.OrdinaryTheory.OrdinaryZFC structure
    satisfies : ⟨ FOL.Semantics.At._⊨_ structure ⊥₀ ⊥₀-rec [] φ ⟩

record SemanticIndependence (φ : Sentence) : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    positive : OrdinaryModel φ
    negative : OrdinaryModel (φ ⇒̇ ⊥̇)

private module N = K14.LCohenModel lem using ( models-not-continuum; ordinaryZFC; structure )

constructible : OrdinaryModel CH
constructible = record
  { structure = 𝒮ʟ
  ; zfc = K15.LContinuum.ground lem
  ; satisfies = K15.LContinuum.models-continuum lem }

cohen : OrdinaryModel (CH ⇒̇ ⊥̇)
cohen = record
  { structure = N.structure
  ; zfc = N.ordinaryZFC
  ; satisfies = N.models-not-continuum }

ch-independence : SemanticIndependence CH
ch-independence = record { positive = constructible ; negative = cohen }

gch-omega-independence : SemanticIndependence GCHω
gch-omega-independence = record
  { positive = record
      { structure = 𝒮ʟ
      ; zfc = K15.LContinuum.ground lem
      ; satisfies = K15.LContinuum.models-omega-continuum lem }
  ; negative = record
      { structure = N.structure
      ; zfc = N.ordinaryZFC
      ; satisfies = K14.LCohenContinuum.models-not-omega-continuum lem } }
