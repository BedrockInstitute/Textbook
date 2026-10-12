{-# OPTIONS --safe --cubical --guardedness #-}
-- S-8, good: one sealed equation, in the module that every consumer imports
-- (here, the top of the same file), pays the conversion once. The consumers
-- read only the equation.
module Examples.S.S8Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

opaque
  same : full size ≡ full′ size
  same = refl

module Consumers (P : Tree → Type) where
  use₁ : P (full size) → P (full′ size)
  use₁ = subst P same

  use₂ : P (full size) → P (full′ size)
  use₂ = subst P same

  use₃ : P (full size) → P (full′ size)
  use₃ = subst P same

  use₄ : P (full size) → P (full′ size)
  use₄ = subst P same
