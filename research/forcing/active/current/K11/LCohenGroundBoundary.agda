{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K11.LCohenGroundBoundary {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import FOL.ZFStructure using ( module hPropView )
import Forcing.OrdinalSyntax
import K11.LCohen
import Forcing.CohenGroundBoundary

private module Original = K11.LCohen {ℓ} lem using ( second-hartogs; module Family; module Generic; module Ground; module Theory )
open hPropView Original.Ground.structure
private module Supplier = Forcing.CohenGroundBoundary.FromZFC.OnCardinal.AtGeneric Original.Ground.structure Original.Theory.ordinaryZFC lem Original.second-hartogs Original.Generic.filter Original.Generic.generic using ( generic-name-reading; generic-set; no-new-ordinals )
module Extension = Original.Family.Extension using ( Carrier; membership; structure )
module Ground = Original.Family.Ground using ( embed )
private module Model = hPropView Extension.structure using ( _≈ˢ_ )
private module SourceOrdinals = Forcing.OrdinalSyntax Original.Ground.structure using ( Ordinal )
private module TargetOrdinals = Forcing.OrdinalSyntax Extension.structure using ( Ordinal )

no-new-ordinals : (y : Extension.Carrier) → ⟨ TargetOrdinals.Ordinal y ⟩
  → ⟨ ∃[ α ∶ S ] SourceOrdinals.Ordinal α ⊓ Model._≈ˢ_ (Ground.embed α) y ⟩
no-new-ordinals = Supplier.no-new-ordinals

generic-set : Extension.Carrier
generic-set = Supplier.generic-set

generic-name-reading : (y : Extension.Carrier)
  → Extension.membership y generic-set ≡ (∃[ p ∶ S ] Original.Generic.filter p ⊓ Model._≈ˢ_ (Ground.embed p) y)
generic-name-reading = Supplier.generic-name-reading
