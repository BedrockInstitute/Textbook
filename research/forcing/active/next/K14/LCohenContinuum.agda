{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )

module K14.LCohenContinuum {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import FOL.ZFStructure using ( ZFStructure; sheafTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; module Connectives )
open import K14.LCohenModel nr Ω♯r using ( structure; ordinaryZFC; sheafQ; not-continuum )
open import Forcing.AxiomSyntax using ( PureFormula )
open import FOL.Semantics structure (sheafTruth (ZFStructure.S structure)) using ( module At )
import Forcing.OmegaContinuum
import Forcing.GeneralizedContinuum

open Connectives {ℓ} {ℓ-suc ℓ}
open At ⊥₀ (⊥₀-rec {A = ZFStructure.S structure}) using ( _⊨_ )

omegaSentence : PureFormula zero
omegaSentence = Forcing.OmegaContinuum.notOmegaContinuumSentence structure

generalizedSentence : PureFormula zero
generalizedSentence = Forcing.GeneralizedContinuum.notGeneralizedContinuumSentence structure

NotOmegaContinuum : Type (ℓ-suc ℓ)
NotOmegaContinuum = ⟨ Forcing.OmegaContinuum.OmegaContinuum structure ⇒̃ ⊥̃ ⟩♯

NotGeneralizedContinuum : Type (ℓ-suc ℓ)
NotGeneralizedContinuum = ⟨ Forcing.GeneralizedContinuum.GeneralizedContinuum structure ⇒̃ ⊥̃ ⟩♯

abstract
  not-omega-continuum : NotOmegaContinuum
  not-omega-continuum = Forcing.OmegaContinuum.FromZFC.not-continuum-implies-not-omega
    structure ordinaryZFC sheafQ nr not-continuum

  not-generalized-continuum : NotGeneralizedContinuum
  not-generalized-continuum = Forcing.GeneralizedContinuum.FromZFC.not-continuum-implies-not-generalized
    structure ordinaryZFC sheafQ nr not-continuum

  models-not-omega-continuum : ⟨ [] ⊨ omegaSentence ⟩♯
  models-not-omega-continuum = subst ⟨_⟩♯
    (sym (Forcing.OmegaContinuum.WithConstants.not-omega-continuum-reading structure ⊥₀ (⊥₀-rec {A = ZFStructure.S structure})))
    not-omega-continuum

  models-not-generalized-continuum : ⟨ [] ⊨ generalizedSentence ⟩♯
  models-not-generalized-continuum = subst ⟨_⟩♯
    (sym (Forcing.GeneralizedContinuum.WithConstants.not-generalized-continuum-reading structure ⊥₀ (⊥₀-rec {A = ZFStructure.S structure})))
    not-generalized-continuum
