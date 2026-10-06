{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K10.LCohenCompletion {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import FOL.ZFStructure using ( module hPropView )
open import L.Constructible {ℓ} using ( 𝒮ʟ )
import K10.LOrdinaryZFC
import Forcing.CohenCompletion
import Forcing.CohenIndex

open hPropView 𝒮ʟ

private module Theory = K10.LOrdinaryZFC {ℓ} lem using ( ordinaryZFC; module Hartogs; module Naturals )
private module Actual = Forcing.CohenCompletion.FromZFC 𝒮ʟ Theory.ordinaryZFC lem using ( module OnCardinal )
private module Index = Forcing.CohenIndex.FromZFC 𝒮ʟ Theory.ordinaryZFC lem using ( second-hartogs; second-hartogs-reading )

abstract
  κ : S
  κ = Index.second-hartogs

  κ-reading : κ ≡ Theory.Hartogs.hartogs (Theory.Hartogs.hartogs Theory.Naturals.ω)
  κ-reading = Index.second-hartogs-reading

module Completed = Actual.OnCardinal κ

open Completed public
  using ( B; R; lattice; complement; complete; principal-graph; map-reading; map-total; map-nonzero; nontrivial
        ; sentence-fullness
        ; module Cohen; module Completion; module Algebra; module BooleanConditions; module Values; module Logical
        ; module Quantifiers; module Sentences; module FormulaPools; module Maximum
        ; module SentenceMaximum )
