{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CohenGroundBoundary {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( recΩ; isSheaf; module Connectives )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Generic 𝒮 using ( Generic )
import Forcing.CohenNotCH
import Forcing.CohenOrdinals
import Forcing.GenericName

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}

module FromZFC (model : OrdinaryZFC) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  private module Ordinals = Forcing.CohenOrdinals.FromZFC 𝒮 model sheafS nr using ( module OnCardinal )
  private module Names = Forcing.GenericName.FromZFC 𝒮 model sheafS nr using ( module AtGeneric )
  private module Theorems = Forcing.CohenNotCH.FromZFC 𝒮 model sheafS nr using ( module OnCardinal )

  module OnCardinal (κ : S) where

    module Cohen = Ordinals.OnCardinal.Cohen κ using ( base; carrier; order; relation )

    module AtGeneric (U : S → Ω♯⁺ ℓ)
      (generic : Generic Cohen.carrier Cohen.relation Cohen.carrier U) where

      private module Coverage = Ordinals.OnCardinal.AtGeneric κ U generic using ( no-new-ordinals; module Extension; module Ground )
      private module Theorem = Theorems.OnCardinal.AtGeneric κ U generic using ( module Family )
      private module Filters = Names.AtGeneric Cohen.carrier Cohen.relation Cohen.carrier Cohen.order U generic using ( module AtBase; module Extension )
      private module FilterName = Filters.AtBase Cohen.base Theorem.Family.base-generic using ( generic-name-reading; generic-set; module Ground )
      module Extension = Coverage.Extension using ( sheafQ; Carrier; ValidName; membership; representative; structure; value; value-membership )
      module Ground = Coverage.Ground using ( embed; value-reading; checked-value )
      private module Model = ZFStructure Extension.structure using ( _≈ˢ_; isSetS )
      open Coverage public using ( no-new-ordinals )

      private
        ground-agreement : (p : S) → FilterName.Ground.embed p ≡ Ground.embed p
        ground-agreement p = recΩ (Model._≈ˢ_ _ _)
          (λ { (s , checked , same) → sym same ∙ Ground.value-reading p s checked })
          (FilterName.Ground.checked-value p)

      generic-set : Extension.Carrier
      generic-set = FilterName.generic-set

      generic-name-reading : (y : Extension.Carrier)
        → Extension.membership y generic-set ≡ (∃̃[ p ∶ S ] U p ∧̃ Model._≈ˢ_ (Ground.embed p) y)
      generic-name-reading y = FilterName.generic-name-reading y
        ∙ cong (λ f → ∃̃[ p ∶ S ] U p ∧̃ Model._≈ˢ_ (f p) y) (funExt ground-agreement)
