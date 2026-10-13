{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )

module K15.LContinuum {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import FOL.ZFStructure using ( ZFStructure; stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̄ʟ )
open import K10.LDescribes {ℓ} Ω♯r using ( definableL )
open import Forcing.OrdinaryTheory 𝒮̄ʟ using ( OrdinaryZFC )
open import Forcing.Continuum 𝒮̄ʟ using ( Continuum; continuumSentence )
open import Forcing.OmegaContinuum 𝒮̄ʟ using ( OmegaContinuum; omegaContinuumSentence )
import FOL.Semantics
import Compatibility.ContinuumSyntax
import Forcing.ContinuumPredicateAlignment
import Forcing.Continuum
import Forcing.OmegaContinuum
import K10.LOrdinaryZFC
import K15.OmegaCardinal
import K15.LOmegaContinuum

open ZFStructure 𝒮̄ʟ using ( S )

private module Old = Compatibility.ContinuumSyntax 𝒮̄ʟ using ( CHsent; GCHωsent )
private module Semantics = FOL.Semantics 𝒮̄ʟ (stableTruth _) using ( module At )
private module Literal = Semantics.At S id using ( _⊨_ )

module Model = Semantics.At ⊥₀ ⊥₀-rec using ( _⊨_ )

ground : OrdinaryZFC
ground = K10.LOrdinaryZFC.ordinaryZFC ds Ω♯r

private module Alignment = Forcing.ContinuumPredicateAlignment.FromZFC 𝒮̄ʟ ground (definableL ds) using ( ch-sentence-reading; omega-sentence-reading )
private module Omega = Forcing.OmegaContinuum.FromZFC 𝒮̄ʟ ground (definableL ds) using ( omega-implies-continuum )

abstract
  models-historical-gch-omega : ⟨ Literal._⊨_ [] Old.GCHωsent ⟩♯
  models-historical-gch-omega = K15.LOmegaContinuum.L-GCHωsent ds Ω♯r
    (K15.OmegaCardinal.Internal.ωʟ-IsCardinalL Ω♯r ds)

  omega-continuum : ⟨ OmegaContinuum ⟩♯
  omega-continuum = subst ⟨_⟩♯ Alignment.omega-sentence-reading models-historical-gch-omega

  continuum : ⟨ Continuum ⟩♯
  continuum = Omega.omega-implies-continuum omega-continuum

  models-continuum : ⟨ Model._⊨_ [] continuumSentence ⟩♯
  models-continuum = subst ⟨_⟩♯
    (sym (Forcing.Continuum.WithConstants.continuum-reading 𝒮̄ʟ ⊥₀ ⊥₀-rec)) continuum

  models-omega-continuum : ⟨ Model._⊨_ [] omegaContinuumSentence ⟩♯
  models-omega-continuum = subst ⟨_⟩♯
    (sym (Forcing.OmegaContinuum.WithConstants.omega-continuum-reading 𝒮̄ʟ ⊥₀ ⊥₀-rec))
    omega-continuum

  models-historical-ch : ⟨ Literal._⊨_ [] Old.CHsent ⟩♯
  models-historical-ch = subst ⟨_⟩♯ (sym Alignment.ch-sentence-reading) continuum
