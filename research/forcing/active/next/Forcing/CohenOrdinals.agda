{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CohenOrdinals {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( recΩ; isSheaf; ⟨_⟩♯; map♯; module Connectives )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Generic 𝒮 using ( Generic )
import Forcing.OrdinalSyntax
import Forcing.CohenNotCH
import Forcing.NoNewOrdinals

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}

module FromZFC (model : OrdinaryZFC) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  private module CohenTheorem = Forcing.CohenNotCH.FromZFC 𝒮 model sheafS nr using ( module OnCardinal )
  private module Ordinals = Forcing.NoNewOrdinals.FromZFC 𝒮 model sheafS nr using ( module AtGeneric )
  private module SourceOrdinals = Forcing.OrdinalSyntax 𝒮 using ( Ordinal )

  module OnCardinal (κ : S) where

    module Cohen = CohenTheorem.OnCardinal.Cohen κ

    module AtGeneric (U : S → Ω♯⁺ ℓ)
      (generic : Generic Cohen.carrier Cohen.relation Cohen.carrier U) where

      private module Theorem = CohenTheorem.OnCardinal.AtGeneric κ U generic using ( module Extension; module Family; module Ground )
      module Extension = Theorem.Extension using ( sheafQ; Carrier; ValidName; membership; representative; structure; value; value-membership )
      module Ground = Theorem.Ground using ( embed; value-reading; checked-value )
      private module Native = Ordinals.AtGeneric Cohen.carrier Cohen.relation Cohen.carrier Cohen.order U generic using ( module AtBase )
      private module Model = ZFStructure Extension.structure using ( _≈ˢ_; isSetS )
      private module TargetOrdinals = Forcing.OrdinalSyntax Extension.structure using ( Ordinal )

      private
        ground-agreement : (a : S) → Native.AtBase.Ground.embed Cohen.base Theorem.Family.base-generic a ≡ Ground.embed a
        ground-agreement a = recΩ (Model._≈ˢ_ (Native.AtBase.Ground.embed Cohen.base Theorem.Family.base-generic a) (Ground.embed a))
          (λ { (s , checked , same) → sym same ∙ Ground.value-reading a s checked })
          (Native.AtBase.Ground.checked-value Cohen.base Theorem.Family.base-generic a)

      no-new-ordinals : (y : Extension.Carrier) → ⟨ TargetOrdinals.Ordinal y ⟩♯
        → ⟨ ∃̃[ α ∶ S ] SourceOrdinals.Ordinal α ∧̃ Model._≈ˢ_ (Ground.embed α) y ⟩♯
      no-new-ordinals y ordinal = map♯ (λ { (α , oldOrdinal , same) → α , oldOrdinal ,
        sym (ground-agreement α) ∙ same })
        (Native.AtBase.no-new-ordinals Cohen.base Theorem.Family.base-generic y ordinal)
