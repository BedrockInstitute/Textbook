{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )

module K14.LCohenContinuum {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import FOL.ZFStructure using ( ZFStructure; stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import K14.LCohenModel ds Ω♯r using ( structure; ordinaryZFC; describesQ; not-continuum )
open import Forcing.AxiomSyntax using ( PureFormula )
open import FOL.Semantics structure (stableTruth (ZFStructure.S structure)) using ( module At )
import Forcing.OmegaContinuum
import Forcing.GeneralizedContinuum
open import Forcing.Stable using ( ⊥̃; _⇒̃_ )

open At ⊥₀ (⊥₀-rec {A = ZFStructure.S structure}) using ( _⊨_ )

omegaSentence : PureFormula zero
omegaSentence = Forcing.OmegaContinuum.notOmegaContinuumSentence structure

generalizedSentence : PureFormula zero
generalizedSentence = Forcing.GeneralizedContinuum.notGeneralizedContinuumSentence structure

NotOmegaContinuum : Type (ℓ-suc ℓ)
NotOmegaContinuum = ⟨ Forcing.OmegaContinuum.OmegaContinuum structure ⇒̃ ⊥̃ ⟩♯

NotGeneralizedContinuum : Type (ℓ-suc ℓ)
NotGeneralizedContinuum = ⟨ Forcing.GeneralizedContinuum.GeneralizedContinuum structure ⇒̃ ⊥̃ ⟩♯

private module Omega = Forcing.OmegaContinuum.FromZFC structure ordinaryZFC describesQ using ( not-continuum-implies-not-omega )
private module Generalized = Forcing.GeneralizedContinuum.FromZFC structure ordinaryZFC describesQ using ( not-continuum-implies-not-generalized )

abstract
  not-omega-continuum : NotOmegaContinuum
  not-omega-continuum = Omega.not-continuum-implies-not-omega not-continuum

  not-generalized-continuum : NotGeneralizedContinuum
  not-generalized-continuum = Generalized.not-continuum-implies-not-generalized not-continuum

  models-not-omega-continuum : ⟨ [] ⊨ omegaSentence ⟩♯
  models-not-omega-continuum = subst ⟨_⟩♯
    (sym (Forcing.OmegaContinuum.WithConstants.not-omega-continuum-reading structure ⊥₀ (⊥₀-rec {A = ZFStructure.S structure})))
    not-omega-continuum

  models-not-generalized-continuum : ⟨ [] ⊨ generalizedSentence ⟩♯
  models-not-generalized-continuum = subst ⟨_⟩♯
    (sym (Forcing.GeneralizedContinuum.WithConstants.not-generalized-continuum-reading structure ⊥₀ (⊥₀-rec {A = ZFStructure.S structure})))
    not-generalized-continuum
