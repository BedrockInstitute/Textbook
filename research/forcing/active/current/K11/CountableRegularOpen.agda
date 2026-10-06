{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module K11.CountableRegularOpen {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Generic 𝒮 using ( Generic; Positive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
import Forcing.OrdinaryOperations
import K11.GenericBridge
import Forcing.RegularOpenGenericCorrespondence

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ)
  (enumeration : ℕ → S)
  (covers : (x : S) → ∥ Σ[ n ∶ ℕ ] (enumeration n ≡ x) ∥₁) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model
  private module Supplied = K11.GenericBridge.WithSeparation 𝒮 lem enumeration covers Sets.hasSeparation
  private module Bridges = Forcing.RegularOpenGenericCorrespondence.FromZFC 𝒮 model lem

  module AtOrder (P T w : S) (order : ConditionOrder P T w)
    (base : S) (positive : ⟨ Positive P w base ⟩) where

    module Poset = Supplied.AtOrder P T w order base positive
    module Bridge = Bridges.AtOrder P T w order

    poset-filter : S → hProp ℓ
    poset-filter = Poset.filter

    poset-generic : Generic P T w poset-filter
    poset-generic = Poset.generic

    boolean-filter : S → hProp ℓ
    boolean-filter = Bridge.forward poset-filter

    boolean-generic : Generic Bridge.B Bridge.R Bridge.z boolean-filter
    boolean-generic = Bridge.to-generic poset-filter poset-generic

    source-roundtrip : Bridge.backward boolean-filter ≡ poset-filter
    source-roundtrip = Bridge.source-roundtrip poset-filter poset-generic

    target-roundtrip : Bridge.forward (Bridge.backward boolean-filter) ≡ boolean-filter
    target-roundtrip = Bridge.target-roundtrip boolean-filter boolean-generic
