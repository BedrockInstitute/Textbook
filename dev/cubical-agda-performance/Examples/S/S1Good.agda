{-# OPTIONS --safe --cubical --guardedness #-}
-- S-1, good: the construction is sealed where it is born, together with its
-- specification. The specification is proved at a variable depth, so the seal
-- costs nothing, and consumers transport along it instead of unfolding.
module Examples.S.S1Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

opaque
  big : Tree
  big = full size

  big-spec : big ≡ full′ size
  big-spec = full≡full′ size

module Consumers (P : Tree → Type) where
  use₁ : P big → P (full′ size)
  use₁ = subst P big-spec

  use₂ : P big → P (full′ size)
  use₂ = subst P big-spec

  use₃ : P big → P (full′ size)
  use₃ = subst P big-spec
