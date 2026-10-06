{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K14.LCohenContinuum {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import K14.LCohenModel lem using ( structure; ordinaryZFC; not-continuum )
open import Forcing.AxiomSyntax using ( PureFormula )
open import FOL.Semantics structure using ( module At )
import Forcing.OmegaContinuum
import Forcing.GeneralizedContinuum

open At ⊥₀ ⊥₀-rec using ( _⊨_ )

omegaSentence : PureFormula zero
omegaSentence = Forcing.OmegaContinuum.notOmegaContinuumSentence structure

generalizedSentence : PureFormula zero
generalizedSentence = Forcing.GeneralizedContinuum.notGeneralizedContinuumSentence structure

abstract
  not-omega-continuum : ⟨ Forcing.OmegaContinuum.OmegaContinuum structure ⇒ ⊥ {ℓ-suc ℓ} ⟩
  not-omega-continuum = Forcing.OmegaContinuum.FromZFC.not-continuum-implies-not-omega
    structure ordinaryZFC lem not-continuum

  not-generalized-continuum : ⟨ Forcing.GeneralizedContinuum.GeneralizedContinuum structure ⇒ ⊥ {ℓ-suc ℓ} ⟩
  not-generalized-continuum = Forcing.GeneralizedContinuum.FromZFC.not-continuum-implies-not-generalized
    structure ordinaryZFC lem not-continuum

  models-not-omega-continuum : ⟨ [] ⊨ omegaSentence ⟩
  models-not-omega-continuum = subst ⟨_⟩
    (sym (Forcing.OmegaContinuum.WithConstants.not-omega-continuum-reading structure ⊥₀ ⊥₀-rec))
    not-omega-continuum

  models-not-generalized-continuum : ⟨ [] ⊨ generalizedSentence ⟩
  models-not-generalized-continuum = subst ⟨_⟩
    (sym (Forcing.GeneralizedContinuum.WithConstants.not-generalized-continuum-reading structure ⊥₀ ⊥₀-rec))
    not-generalized-continuum
