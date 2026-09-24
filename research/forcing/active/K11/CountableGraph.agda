{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Truth
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure )
open import Cubical.HITs.PropositionalTruncation using ( ∥_∥₁ )
import NameKernel
import OrdinaryProfile

module K11.CountableGraph
  {ℓ} (𝒮 : ZFStructure (hPropAlgebra ℓ))
  (families : NameKernel.Families 𝒮)
  (accessible : NameKernel.Accessibility 𝒮)
  (pow : OrdinaryProfile.PowerSet 𝒮)
  (κ w : ZFStructure.S 𝒮)
  (lem : LEM ℓ)
  (ν : ℕ → ZFStructure.S 𝒮)
  (ν-covers : (x : ZFStructure.S 𝒮)
    → ∥ Σ[ n ∈ ℕ ] ⟨ ZFStructure._≈ˢ_ 𝒮 (ν n) x ⟩ ∥₁)
  where

open import FOL.ZFStructure using ( module hPropStructure )
import K11.CohenGeneric
import InternalCohenValues

open TruthAlgebra (hPropAlgebra ℓ)
open hPropStructure 𝒮

module Supplier = K11.CohenGeneric 𝒮 families pow κ w lem
  using ( module General; module FS; module K )
private module Constructed = Supplier.General.FromCarrier ν ν-covers
          using ( genericSet; generic )
module Values = InternalCohenValues 𝒮 families accessible pow κ w
  using ( module AtGeneric; module Graph; module PS )
module Graph = Values.Graph using ( graph; graphCode; vertex )

G : Supplier.FS.Sub
G = Constructed.genericSet

generic : Supplier.K.isGeneric G
generic = Constructed.generic

module AtGeneric = Values.AtGeneric G (Supplier.K.generic-inhabited G generic)
  using ( module E; graph-value )
module E = AtGeneric.E using ( _∈[G]_; _≈[G]_ )

graph-value : (χ : S) → (χ E.∈[G] Graph.graphCode) ≡
  ⋁ S (λ α → (α ∈ˢ κ) ⊓ (χ E.≈[G] fst (Graph.vertex α)))
graph-value = AtGeneric.graph-value
