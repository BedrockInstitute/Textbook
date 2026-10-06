{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.CohenGenericCorrespondence {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Generic 𝒮 using ( Generic )
import Forcing.Cohen
import Forcing.CohenCompletion
import Forcing.RegularOpenGenericCorrespondence

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module Conditions = Forcing.Cohen.FromZFC 𝒮 model lem using ( module OnCardinal )
  private module Completions = Forcing.CohenCompletion.FromZFC 𝒮 model lem using ( module OnCardinal )
  private module Bridges = Forcing.RegularOpenGenericCorrespondence.FromZFC 𝒮 model lem using ( module AtOrder )

  module OnCardinal (κ : S) where

    module Cohen = Conditions.OnCardinal κ using ( carrier; order; relation )
    module Completion = Completions.OnCardinal κ using ( B; R; module Algebra )
    module Bridge = Bridges.AtOrder Cohen.carrier Cohen.relation Cohen.carrier Cohen.order using ( B; R; backward; forward; from-generic; source-roundtrip; target-roundtrip; to-generic )
    open Bridge public using ( forward; backward; source-roundtrip; target-roundtrip )

    carrier-agreement : Bridge.B ≡ Completion.B
    carrier-agreement = refl

    relation-agreement : Bridge.R ≡ Completion.R
    relation-agreement = refl

    to-generic : (U : S → hProp ℓ) → Generic Cohen.carrier Cohen.relation Cohen.carrier U
      → Generic Completion.B Completion.R (fst Completion.Algebra.bottom) (forward U)
    to-generic = Bridge.to-generic

    from-generic : (U : S → hProp ℓ)
      → Generic Completion.B Completion.R (fst Completion.Algebra.bottom) U
      → Generic Cohen.carrier Cohen.relation Cohen.carrier (backward U)
    from-generic = Bridge.from-generic
