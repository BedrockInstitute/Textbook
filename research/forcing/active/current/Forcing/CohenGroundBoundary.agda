{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CohenGroundBoundary {ℓ} (𝒮 : ZFStructure ℓ) where

open import FOL.ZFStructure using ( module hPropStructure )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Generic 𝒮 using ( Generic )
import Forcing.CohenNotCH
import Forcing.QuotientPresentation
import Forcing.CohenOrdinals
import Forcing.GenericName

open hPropStructure 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module Ordinals = Forcing.CohenOrdinals.FromZFC 𝒮 model lem
  private module Names = Forcing.GenericName.FromZFC 𝒮 model lem
  private module Theorems = Forcing.CohenNotCH.FromZFC 𝒮 model lem

  module OnCardinal (κ : S) where

    module Cohen = Ordinals.OnCardinal.Cohen κ

    module AtGeneric (U : S → hProp ℓ)
      (generic : Generic Cohen.carrier Cohen.relation Cohen.carrier U) where

      private module Coverage = Ordinals.OnCardinal.AtGeneric κ U generic
      private module Theorem = Theorems.OnCardinal.AtGeneric κ U generic
      private module Filters = Names.AtGeneric Cohen.carrier Cohen.relation Cohen.carrier Cohen.order U generic
      private module FilterName = Filters.AtBase Cohen.base Theorem.Family.base-generic
      module Extension = Coverage.Extension
      module Ground = Coverage.Ground
      private module Model = hPropStructure Extension.structure
      private module Presentation = Forcing.QuotientPresentation Extension.structure Extension.ValidName Extension.value Extension.representative
      private module Agreement = Presentation.Along Filters.Extension.membership (λ s t → Extension.value-membership s t ∙ sym (Filters.Extension.value-membership s t))
      open Coverage public using ( no-new-ordinals )

      private
        ground-agreement : (p : S) → FilterName.Ground.embed p ≡ Ground.embed p
        ground-agreement p = rec₁ (Model.isSetS _ _)
          (λ { (s , checked , same) → sym same ∙ Ground.value-reading p s checked })
          (FilterName.Ground.checked-value p)

      generic-set : Extension.Carrier
      generic-set = FilterName.generic-set

      generic-name-reading : (y : Extension.Carrier)
        → Extension.membership y generic-set ≡ (∃[ p ∶ S ] U p ⊓ Model._≈ˢ_ (Ground.embed p) y)
      generic-name-reading y = Agreement.agreement y generic-set ∙ FilterName.generic-name-reading y
        ∙ cong (λ f → ∃[ p ∶ S ] U p ⊓ Model._≈ˢ_ (f p) y) (funExt ground-agreement)
