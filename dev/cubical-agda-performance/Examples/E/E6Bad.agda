{-# OPTIONS --safe --cubical --guardedness #-}
-- E-6, bad: a two-indexed clause grid whose codomain names the concrete tree
-- `full size`. Each of the 36 clauses returns a value stated at the other
-- spelling `full′ size`, so every clause pays its own conversion against the
-- heavy codomain.
module Examples.E.E6Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 14

data Six : Type where
  s₁ s₂ s₃ s₄ s₅ s₆ : Six

module _ (P : Tree → Type) (same other : P (full′ size)) where
  grid : Six → Six → P (full size)
  grid s₁ s₁ = same
  grid s₁ s₂ = other
  grid s₁ s₃ = other
  grid s₁ s₄ = other
  grid s₁ s₅ = other
  grid s₁ s₆ = other
  grid s₂ s₁ = other
  grid s₂ s₂ = same
  grid s₂ s₃ = other
  grid s₂ s₄ = other
  grid s₂ s₅ = other
  grid s₂ s₆ = other
  grid s₃ s₁ = other
  grid s₃ s₂ = other
  grid s₃ s₃ = same
  grid s₃ s₄ = other
  grid s₃ s₅ = other
  grid s₃ s₆ = other
  grid s₄ s₁ = other
  grid s₄ s₂ = other
  grid s₄ s₃ = other
  grid s₄ s₄ = same
  grid s₄ s₅ = other
  grid s₄ s₆ = other
  grid s₅ s₁ = other
  grid s₅ s₂ = other
  grid s₅ s₃ = other
  grid s₅ s₄ = other
  grid s₅ s₅ = same
  grid s₅ s₆ = other
  grid s₆ s₁ = other
  grid s₆ s₂ = other
  grid s₆ s₃ = other
  grid s₆ s₄ = other
  grid s₆ s₅ = other
  grid s₆ s₆ = same
