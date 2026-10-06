{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.CohenOrdinals {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Generic 𝒮 using ( Generic )
import Forcing.OrdinalSyntax
import Forcing.CohenNotCH
import Forcing.NoNewOrdinals

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module CohenTheorem = Forcing.CohenNotCH.FromZFC 𝒮 model lem using ( module OnCardinal )
  private module Ordinals = Forcing.NoNewOrdinals.FromZFC 𝒮 model lem using ( module AtGeneric )
  private module SourceOrdinals = Forcing.OrdinalSyntax 𝒮 using ( Ordinal )

  module OnCardinal (κ : S) where

    module Cohen = CohenTheorem.OnCardinal.Cohen κ

    module AtGeneric (U : S → hProp ℓ)
      (generic : Generic Cohen.carrier Cohen.relation Cohen.carrier U) where

      private module Theorem = CohenTheorem.OnCardinal.AtGeneric κ U generic using ( module Extension; module Family; module Ground )
      module Extension = Theorem.Extension using ( Carrier; ValidName; membership; representative; structure; value; value-membership )
      module Ground = Theorem.Ground using ( embed; value-reading; checked-value )
      private module Native = Ordinals.AtGeneric Cohen.carrier Cohen.relation Cohen.carrier Cohen.order U generic using ( module AtBase )
      private module Model = hPropView Extension.structure using ( _≈ˢ_; isSetS )
      private module TargetOrdinals = Forcing.OrdinalSyntax Extension.structure using ( Ordinal )

      private
        ground-agreement : (a : S) → Native.AtBase.Ground.embed Cohen.base Theorem.Family.base-generic a ≡ Ground.embed a
        ground-agreement a = rec₁ (Model.isSetS _ _)
          (λ { (s , checked , same) → sym same ∙ Ground.value-reading a s checked })
          (Native.AtBase.Ground.checked-value Cohen.base Theorem.Family.base-generic a)

      no-new-ordinals : (y : Extension.Carrier) → ⟨ TargetOrdinals.Ordinal y ⟩
        → ⟨ ∃[ α ∶ S ] SourceOrdinals.Ordinal α ⊓ Model._≈ˢ_ (Ground.embed α) y ⟩
      no-new-ordinals y ordinal = map₁ (λ { (α , oldOrdinal , same) → α , oldOrdinal ,
        sym (ground-agreement α) ∙ same })
        (Native.AtBase.no-new-ordinals Cohen.base Theorem.Family.base-generic y ordinal)
