{-# OPTIONS --safe --cubical --guardedness #-}
-- C-19, bad: the successor is the layered `sucV x = ⋃ ⁅ x , ⁅ x ⁆s ⁆`. A
-- membership witness must name an element of the union's member type, a
-- quotient over a Σ of the pair's and the singleton's member types, and its
-- check reduces the presentation through every layer.
module Examples.C.C19Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Data.Unit
open import Cubical.Data.Bool
open import Cubical.HITs.SetQuotients using ([_])
open import Examples.Common.Hierarchy

module _ (x : 𝕍) where
  mem₁ : ⟨ x ∈ₛ sucV x ⟩
  mem₁ = [ [ lift true ] , [ lift tt ] ] , ∼refl x

  mem₂ : ⟨ sucV x ∈ₛ sucV (sucV x) ⟩
  mem₂ = [ [ lift true ] , [ lift tt ] ] , ∼refl (sucV x)
