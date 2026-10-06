{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K11.LCohenGenericCorrespondence {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

import K11.LCohen
import Forcing.Generic
import Forcing.CohenGenericCorrespondence

private module Existing = K11.LCohen {ℓ} lem using ( second-hartogs; module Generic; module Ground; module Theory )
private module Bridges = Forcing.CohenGenericCorrespondence.FromZFC Existing.Ground.structure Existing.Theory.ordinaryZFC lem using ( module OnCardinal )

module Bridge = Bridges.OnCardinal Existing.second-hartogs using ( backward; forward; source-roundtrip; target-roundtrip; to-generic; module Completion )
private module G = Forcing.Generic Existing.Ground.structure using ( Generic )

boolean-filter : Existing.Ground.Carrier → hProp (ℓ-suc ℓ)
boolean-filter = Bridge.forward Existing.Generic.filter

boolean-generic : G.Generic Bridge.Completion.B Bridge.Completion.R
  (fst Bridge.Completion.Algebra.bottom) boolean-filter
boolean-generic = Bridge.to-generic Existing.Generic.filter Existing.Generic.generic

source-roundtrip : Bridge.backward boolean-filter ≡ Existing.Generic.filter
source-roundtrip = Bridge.source-roundtrip Existing.Generic.filter Existing.Generic.generic

target-roundtrip : Bridge.forward (Bridge.backward boolean-filter) ≡ boolean-filter
target-roundtrip = Bridge.target-roundtrip boolean-filter boolean-generic
