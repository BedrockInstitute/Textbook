{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )

module K15.SemanticIndependence {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import FOL.ZFStructure using ( ZFStructure; sheafTruth )
open import Base.DoubleNegationSheaf using ( Ω♯⁺; ⟨_⟩♯ )
open import FOL.Syntax using ( _⇒̇_; ⊥̇ )
open import Forcing.AxiomSyntax using ( Sentence )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ )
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
    structure : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)
    zfc : Forcing.OrdinaryTheory.OrdinaryZFC structure
    satisfies : ⟨ FOL.Semantics.At._⊨_ structure (sheafTruth (ZFStructure.S structure)) ⊥₀ (⊥₀-rec {A = ZFStructure.S structure}) [] φ ⟩♯

record SemanticIndependence (φ : Sentence) : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    positive : OrdinaryModel φ
    negative : OrdinaryModel (φ ⇒̇ ⊥̇)

private
  module N = K14.LCohenModel nr Ω♯r using ( models-not-continuum; negativeSentence; ordinaryZFC; structure )
  module C = K14.LCohenContinuum nr Ω♯r using ( models-not-omega-continuum; omegaSentence )

  Satisfies : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ) → Sentence → Type (ℓ-suc ℓ)
  Satisfies 𝒯 φ = ⟨ FOL.Semantics.At._⊨_ 𝒯 (sheafTruth (ZFStructure.S 𝒯)) ⊥₀ (⊥₀-rec {A = ZFStructure.S 𝒯}) [] φ ⟩♯

  along : (𝒯 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) (φ ψ : Sentence) → φ ≡ ψ → Satisfies 𝒯 φ → Satisfies 𝒯 ψ
  along 𝒯 φ ψ same = subst (Satisfies 𝒯) same

constructible : OrdinaryModel CH
constructible = record
  { structure = 𝒮ʟ
  ; zfc = K15.LContinuum.ground nr Ω♯r
  ; satisfies = along 𝒮ʟ (Forcing.Continuum.continuumSentence 𝒮ʟ) CH refl (K15.LContinuum.models-continuum nr Ω♯r) }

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
      { structure = 𝒮ʟ
      ; zfc = K15.LContinuum.ground nr Ω♯r
      ; satisfies = along 𝒮ʟ (Forcing.OmegaContinuum.omegaContinuumSentence 𝒮ʟ) GCHω refl (K15.LContinuum.models-omega-continuum nr Ω♯r) }
  ; negative = record
      { structure = N.structure
      ; zfc = N.ordinaryZFC
      ; satisfies = along N.structure C.omegaSentence (GCHω ⇒̇ ⊥̇) refl C.models-not-omega-continuum } }
