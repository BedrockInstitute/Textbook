{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )

module K15.SemanticIndependence {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import FOL.ZFStructure using ( ZFStructure; stableTruth )
open import Base.DoubleNegationSheaf using ( Ω♯; ⟨_⟩♯ )
open import FOL.Syntax using ( _⇒̇_; ⊥̇ )
open import Forcing.AxiomSyntax using ( Sentence )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̄ʟ )
import FOL.Semantics
import Forcing.OrdinaryTheory
import Forcing.Continuum
import Forcing.OmegaContinuum
import K14.LCohenModel
import K14.LCohenContinuum
import K15.LContinuum

CH : Sentence
CH = Forcing.Continuum.continuumSentence 𝒮̄ʟ

GCHω : Sentence
GCHω = Forcing.OmegaContinuum.omegaContinuumSentence 𝒮̄ʟ

record OrdinaryModel (φ : Sentence) : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    structure : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))
    zfc : Forcing.OrdinaryTheory.OrdinaryZFC structure
    satisfies : ⟨ FOL.Semantics.At._⊨_ structure (stableTruth (ZFStructure.S structure)) ⊥₀ (⊥₀-rec {A = ZFStructure.S structure}) [] φ ⟩♯

record SemanticIndependence (φ : Sentence) : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    positive : OrdinaryModel φ
    negative : OrdinaryModel (φ ⇒̇ ⊥̇)

private
  module N = K14.LCohenModel ds Ω♯r using ( models-not-continuum; negativeSentence; ordinaryZFC; structure )
  module C = K14.LCohenContinuum ds Ω♯r using ( models-not-omega-continuum; omegaSentence )

  Satisfies : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ)) → Sentence → Type (ℓ-suc ℓ)
  Satisfies 𝒯 φ = ⟨ FOL.Semantics.At._⊨_ 𝒯 (stableTruth (ZFStructure.S 𝒯)) ⊥₀ (⊥₀-rec {A = ZFStructure.S 𝒯}) [] φ ⟩♯

  along : (𝒯 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) (φ ψ : Sentence) → φ ≡ ψ → Satisfies 𝒯 φ → Satisfies 𝒯 ψ
  along 𝒯 φ ψ same = subst (Satisfies 𝒯) same

constructible : OrdinaryModel CH
constructible = record
  { structure = 𝒮̄ʟ
  ; zfc = K15.LContinuum.ground ds Ω♯r
  ; satisfies = along 𝒮̄ʟ (Forcing.Continuum.continuumSentence 𝒮̄ʟ) CH refl (K15.LContinuum.models-continuum ds Ω♯r) }

cohen : OrdinaryModel (CH ⇒̇ ⊥̇)
cohen = record
  { structure = N.structure
  ; zfc = N.ordinaryZFC
  ; satisfies = along N.structure N.negativeSentence (CH ⇒̇ ⊥̇) refl N.models-not-continuum }

ch-independence : SemanticIndependence CH
ch-independence = record { positive = constructible ; negative = cohen }

gch-omega-independence : SemanticIndependence GCHω
gch-omega-independence = record
  { positive = record
      { structure = 𝒮̄ʟ
      ; zfc = K15.LContinuum.ground ds Ω♯r
      ; satisfies = along 𝒮̄ʟ (Forcing.OmegaContinuum.omegaContinuumSentence 𝒮̄ʟ) GCHω refl (K15.LContinuum.models-omega-continuum ds Ω♯r) }
  ; negative = record
      { structure = N.structure
      ; zfc = N.ordinaryZFC
      ; satisfies = along N.structure C.omegaSentence (GCHω ⇒̇ ⊥̇) refl C.models-not-omega-continuum } }
