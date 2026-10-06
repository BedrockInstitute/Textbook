{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.CohenNameMaps {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.Cohen
import Forcing.CohenCompletion
import Forcing.RegularOpenNames

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module Conditions = Forcing.Cohen.FromZFC 𝒮 model lem using ( module OnCardinal )
  private module Completions = Forcing.CohenCompletion.FromZFC 𝒮 model lem using ( module OnCardinal )
  private module Mappings = Forcing.RegularOpenNames.FromZFC 𝒮 model lem using ( module AtOrder )

  module OnCardinal (κ : S) where

    module Cohen = Conditions.OnCardinal κ using ( carrier; order; relation )
    module Completion = Completions.OnCardinal κ using ( B; R; principal-graph )
    module Names = Mappings.AtOrder Cohen.carrier Cohen.relation Cohen.carrier Cohen.order using ( B; R; backward-entry; backward-graph; backward-tag-reading; forward-entry; forward-graph; forward-tag-reading; from-boolean; from-boolean-reading; from-boolean-valid; to-boolean; to-boolean-reading; to-boolean-valid )
    open Names public using ( forward-graph; backward-graph; to-boolean; from-boolean
      ; to-boolean-valid; from-boolean-valid; to-boolean-reading; from-boolean-reading
      ; forward-tag-reading; backward-tag-reading; forward-entry; backward-entry )

    carrier-agreement : Names.B ≡ Completion.B
    carrier-agreement = refl

    relation-agreement : Names.R ≡ Completion.R
    relation-agreement = refl

    forward-graph-agreement : forward-graph ≡ Completion.principal-graph
    forward-graph-agreement = refl
