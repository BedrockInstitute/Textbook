{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )

module K15.LContinuum {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import FOL.ZFStructure using ( ZFStructure; sheafTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; isSheafL )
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

open ZFStructure 𝒮ʟ using ( S )

private module Old = Compatibility.ContinuumSyntax 𝒮ʟ using ( CHsent; GCHωsent )
private module Semantics = FOL.Semantics 𝒮ʟ (sheafTruth _) using ( module At )
private module Literal = Semantics.At S id using ( _⊨_ )

module Model = Semantics.At ⊥₀ ⊥₀-rec using ( _⊨_ )

ground : OrdinaryZFC
ground = K10.LOrdinaryZFC.ordinaryZFC nr Ω♯r

private module Alignment = Forcing.ContinuumPredicateAlignment.FromZFC 𝒮ʟ ground isSheafL nr using ( ch-sentence-reading; omega-sentence-reading )
private module Omega = Forcing.OmegaContinuum.FromZFC 𝒮ʟ ground isSheafL nr using ( omega-implies-continuum )

abstract
  models-historical-gch-omega : ⟨ Literal._⊨_ [] Old.GCHωsent ⟩♯
  models-historical-gch-omega = K15.LOmegaContinuum.L-GCHωsent nr Ω♯r
    (K15.OmegaCardinal.Internal.ωʟ-IsCardinalL Ω♯r nr)

  omega-continuum : ⟨ OmegaContinuum ⟩♯
  omega-continuum = subst ⟨_⟩♯ Alignment.omega-sentence-reading models-historical-gch-omega

  continuum : ⟨ Continuum ⟩♯
  continuum = Omega.omega-implies-continuum omega-continuum

  models-continuum : ⟨ Model._⊨_ [] continuumSentence ⟩♯
  models-continuum = subst ⟨_⟩♯
    (sym (Forcing.Continuum.WithConstants.continuum-reading 𝒮ʟ ⊥₀ ⊥₀-rec)) continuum

  models-omega-continuum : ⟨ Model._⊨_ [] omegaContinuumSentence ⟩♯
  models-omega-continuum = subst ⟨_⟩♯
    (sym (Forcing.OmegaContinuum.WithConstants.omega-continuum-reading 𝒮ʟ ⊥₀ ⊥₀-rec))
    omega-continuum

  models-historical-ch : ⟨ Literal._⊨_ [] Old.CHsent ⟩♯
  models-historical-ch = subst ⟨_⟩♯ (sym Alignment.ch-sentence-reading) continuum
