{-# OPTIONS --safe --cubical --guardedness #-}
-- M-14, bad: twenty consumed rows and an unconsumed section of three
-- definitions. The section pays its full check time and returns nothing.
module Examples.M.M14Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 16

row₁ : mirror (full 1) ≡ full 1
row₁ = refl

row₂ : mirror (full 2) ≡ full 2
row₂ = refl

row₃ : mirror (full 3) ≡ full 3
row₃ = refl

row₄ : mirror (full 4) ≡ full 4
row₄ = refl

row₅ : mirror (full 5) ≡ full 5
row₅ = refl

row₆ : mirror (full 0) ≡ full 0
row₆ = refl

row₇ : mirror (full 1) ≡ full 1
row₇ = refl

row₈ : mirror (full 2) ≡ full 2
row₈ = refl

row₉ : mirror (full 3) ≡ full 3
row₉ = refl

row₁₀ : mirror (full 4) ≡ full 4
row₁₀ = refl

row₁₁ : mirror (full 5) ≡ full 5
row₁₁ = refl

row₁₂ : mirror (full 0) ≡ full 0
row₁₂ = refl

row₁₃ : mirror (full 1) ≡ full 1
row₁₃ = refl

row₁₄ : mirror (full 2) ≡ full 2
row₁₄ = refl

row₁₅ : mirror (full 3) ≡ full 3
row₁₅ = refl

row₁₆ : mirror (full 4) ≡ full 4
row₁₆ = refl

row₁₇ : mirror (full 5) ≡ full 5
row₁₇ = refl

row₁₈ : mirror (full 0) ≡ full 0
row₁₈ = refl

row₁₉ : mirror (full 1) ≡ full 1
row₁₉ = refl

row₂₀ : mirror (full 2) ≡ full 2
row₂₀ = refl

-- Unconsumed: no row and no other module uses this section.
dead₁ : full size ≡ full′ size
dead₁ = refl

dead₂ : mirror (mirror (full size)) ≡ full′ size
dead₂ = refl

dead₃ : node (full size) leaf ≡ node (full′ size) leaf
dead₃ = refl
