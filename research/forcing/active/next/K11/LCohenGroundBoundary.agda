{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )

module K11.LCohenGroundBoundary {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import FOL.ZFStructure using ( ZFStructure )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
import Forcing.OrdinalSyntax
import K11.LCohen
import Forcing.CohenGroundBoundary
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax )

private module Original = K11.LCohen {ℓ} ds Ω♯r using ( second-hartogs; module Generic; module Ground; module Theory )
open ZFStructure Original.Ground.structure using ( S )

private module Supplier = Forcing.CohenGroundBoundary.FromZFC.OnCardinal.AtGeneric Original.Ground.structure Original.Theory.ordinaryZFC Original.Ground.describes Original.second-hartogs Original.Generic.filter Original.Generic.generic using ( generic-name-reading; generic-set; no-new-ordinals; module Extension; module Ground )
module Extension = Supplier.Extension using ( Carrier; membership; structure )
module Ground = Supplier.Ground using ( embed )
private module Model = ZFStructure Extension.structure using ( _≈ˢ_ )
private module SourceOrdinals = Forcing.OrdinalSyntax Original.Ground.structure using ( Ordinal )
private module TargetOrdinals = Forcing.OrdinalSyntax Extension.structure using ( Ordinal )

no-new-ordinals : (y : Extension.Carrier) → ⟨ TargetOrdinals.Ordinal y ⟩♯
  → ⟨ ∃̄[ α ∶ S ] SourceOrdinals.Ordinal α ∧̃ Model._≈ˢ_ (Ground.embed α) y ⟩♯
no-new-ordinals = Supplier.no-new-ordinals

generic-set : Extension.Carrier
generic-set = Supplier.generic-set

generic-name-reading : (y : Extension.Carrier)
  → Extension.membership y generic-set ≡ (∃̄[ p ∶ S ] Original.Generic.filter p ∧̃ Model._≈ˢ_ (Ground.embed p) y)
generic-name-reading = Supplier.generic-name-reading
