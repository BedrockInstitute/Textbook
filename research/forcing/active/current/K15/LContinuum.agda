{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K15.LContinuum {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import FOL.ZFStructure using ( module hPropView )
open import Forcing.OrdinaryTheory 𝒮ʟ using ( OrdinaryZFC )
open import Forcing.Continuum 𝒮ʟ using ( Continuum; continuumSentence )
open import Forcing.OmegaContinuum 𝒮ʟ using ( OmegaContinuum; omegaContinuumSentence )
import FOL.Semantics
import Compatibility.ContinuumSyntax
import Forcing.ContinuumPredicateAlignment
import Forcing.Continuum
import Forcing.OmegaContinuum
import K10.LOrdinaryZFC
import K15.OmegaCardinal
import K15.LOmegaContinuum

open hPropView 𝒮ʟ

private module Old = Compatibility.ContinuumSyntax 𝒮ʟ using ( CHsent; GCHωsent )
private module Literal = FOL.Semantics.At 𝒮ʟ S id using ( _⊨_ )

module Model = FOL.Semantics.At 𝒮ʟ ⊥₀ ⊥₀-rec using ( _⊨_ )

ground : OrdinaryZFC
ground = K10.LOrdinaryZFC.ordinaryZFC lem

private module Alignment = Forcing.ContinuumPredicateAlignment.FromZFC 𝒮ʟ ground lem using ( ch-sentence-reading; omega-sentence-reading )
private module Omega = Forcing.OmegaContinuum.FromZFC 𝒮ʟ ground lem using ( omega-implies-continuum )

abstract
  models-historical-gch-omega : ⟨ Literal._⊨_ [] Old.GCHωsent ⟩
  models-historical-gch-omega = K15.LOmegaContinuum.L-GCHωsent lem
    (K15.OmegaCardinal.Internal.ωʟ-IsCardinalL {ℓ} lem)

  omega-continuum : ⟨ OmegaContinuum ⟩
  omega-continuum = subst ⟨_⟩ Alignment.omega-sentence-reading models-historical-gch-omega

  continuum : ⟨ Continuum ⟩
  continuum = Omega.omega-implies-continuum omega-continuum

  models-continuum : ⟨ Model._⊨_ [] continuumSentence ⟩
  models-continuum = subst ⟨_⟩
    (sym (Forcing.Continuum.WithConstants.continuum-reading 𝒮ʟ ⊥₀ ⊥₀-rec)) continuum

  models-omega-continuum : ⟨ Model._⊨_ [] omegaContinuumSentence ⟩
  models-omega-continuum = subst ⟨_⟩
    (sym (Forcing.OmegaContinuum.WithConstants.omega-continuum-reading 𝒮ʟ ⊥₀ ⊥₀-rec))
    omega-continuum

  models-historical-ch : ⟨ Literal._⊨_ [] Old.CHsent ⟩
  models-historical-ch = subst ⟨_⟩ (sym Alignment.ch-sentence-reading) continuum
