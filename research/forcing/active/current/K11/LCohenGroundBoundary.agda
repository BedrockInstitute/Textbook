{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K11.LCohenGroundBoundary {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import FOL.ZFStructure using ( module hPropStructure )
import Forcing.OrdinalSyntax
import K11.LCohen
import Forcing.CohenGroundBoundary

private module Original = K11.LCohen {ℓ} lem
open hPropStructure Original.Ground.structure
private module Supplier = Forcing.CohenGroundBoundary.FromZFC.OnCardinal.AtGeneric Original.Ground.structure Original.Theory.ordinaryZFC lem Original.second-hartogs Original.Generic.filter Original.Generic.generic
module Extension = Original.Family.Extension
module Ground = Original.Family.Ground
private module Model = hPropStructure Extension.structure
private module SourceOrdinals = Forcing.OrdinalSyntax Original.Ground.structure
private module TargetOrdinals = Forcing.OrdinalSyntax Extension.structure

no-new-ordinals : (y : Extension.Carrier) → ⟨ TargetOrdinals.Ordinal y ⟩
  → ⟨ ∃[ α ∶ S ] SourceOrdinals.Ordinal α ⊓ Model._≈ˢ_ (Ground.embed α) y ⟩
no-new-ordinals = Supplier.no-new-ordinals

generic-set : Extension.Carrier
generic-set = Supplier.generic-set

generic-name-reading : (y : Extension.Carrier)
  → Extension.membership y generic-set ≡ (∃[ p ∶ S ] Original.Generic.filter p ⊓ Model._≈ˢ_ (Ground.embed p) y)
generic-name-reading = Supplier.generic-name-reading
