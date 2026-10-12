{-# OPTIONS --safe --cubical --guardedness #-}
-- E-6, good: the grid dispatches into a small view with a cheap codomain, and
-- one two-clause function maps the view to the heavy goal. Only those two
-- clauses meet the heavy codomain.
module Examples.E.E6Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 14

data Six : Type where
  s₁ s₂ s₃ s₄ s₅ s₆ : Six

data View : Type where
  diagonal offDiagonal : View

view : Six → Six → View
view s₁ s₁ = diagonal
view s₁ s₂ = offDiagonal
view s₁ s₃ = offDiagonal
view s₁ s₄ = offDiagonal
view s₁ s₅ = offDiagonal
view s₁ s₆ = offDiagonal
view s₂ s₁ = offDiagonal
view s₂ s₂ = diagonal
view s₂ s₃ = offDiagonal
view s₂ s₄ = offDiagonal
view s₂ s₅ = offDiagonal
view s₂ s₆ = offDiagonal
view s₃ s₁ = offDiagonal
view s₃ s₂ = offDiagonal
view s₃ s₃ = diagonal
view s₃ s₄ = offDiagonal
view s₃ s₅ = offDiagonal
view s₃ s₆ = offDiagonal
view s₄ s₁ = offDiagonal
view s₄ s₂ = offDiagonal
view s₄ s₃ = offDiagonal
view s₄ s₄ = diagonal
view s₄ s₅ = offDiagonal
view s₄ s₆ = offDiagonal
view s₅ s₁ = offDiagonal
view s₅ s₂ = offDiagonal
view s₅ s₃ = offDiagonal
view s₅ s₄ = offDiagonal
view s₅ s₅ = diagonal
view s₅ s₆ = offDiagonal
view s₆ s₁ = offDiagonal
view s₆ s₂ = offDiagonal
view s₆ s₃ = offDiagonal
view s₆ s₄ = offDiagonal
view s₆ s₅ = offDiagonal
view s₆ s₆ = diagonal

module _ (P : Tree → Type) (same other : P (full′ size)) where
  toGoal : View → P (full size)
  toGoal diagonal    = same
  toGoal offDiagonal = other

  grid : Six → Six → P (full size)
  grid x y = toGoal (view x y)
