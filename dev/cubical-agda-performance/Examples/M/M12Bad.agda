{-# OPTIONS --safe --cubical --guardedness #-}
-- M-12, bad: a frame binds 60 hypotheses, and its 32 rows use four of them.
-- Every row and every stored type carries the whole telescope.
module Examples.M.M12Bad where

open import Cubical.Foundations.Prelude
open import Examples.Common.Tree

module Frame
  (h₁ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1))
  (h₂ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2))
  (h₃ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3))
  (h₄ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0))
  (h₅ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1))
  (h₆ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2))
  (h₇ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3))
  (h₈ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0))
  (h₉ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1))
  (h₁₀ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2))
  (h₁₁ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3))
  (h₁₂ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0))
  (h₁₃ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1))
  (h₁₄ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2))
  (h₁₅ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3))
  (h₁₆ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0))
  (h₁₇ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1))
  (h₁₈ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2))
  (h₁₉ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3))
  (h₂₀ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0))
  (h₂₁ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1))
  (h₂₂ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2))
  (h₂₃ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3))
  (h₂₄ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0))
  (h₂₅ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1))
  (h₂₆ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2))
  (h₂₇ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3))
  (h₂₈ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0))
  (h₂₉ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1))
  (h₃₀ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2))
  (h₃₁ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3))
  (h₃₂ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0))
  (h₃₃ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1))
  (h₃₄ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2))
  (h₃₅ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3))
  (h₃₆ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0))
  (h₃₇ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1))
  (h₃₈ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2))
  (h₃₉ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3))
  (h₄₀ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0))
  (h₄₁ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1))
  (h₄₂ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2))
  (h₄₃ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3))
  (h₄₄ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0))
  (h₄₅ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1))
  (h₄₆ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2))
  (h₄₇ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3))
  (h₄₈ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0))
  (h₄₉ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1))
  (h₅₀ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2))
  (h₅₁ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3))
  (h₅₂ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0))
  (h₅₃ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1))
  (h₅₄ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2))
  (h₅₅ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3))
  (h₅₆ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0))
  (h₅₇ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1))
  (h₅₈ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2))
  (h₅₉ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3))
  (h₆₀ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0))
  where

  row₁ : mirror (mirror (node (full 1) (full 1))) ≡ node (full 1) (full 1)
  row₁ = h₁ (full 1)

  row₂ : mirror (mirror (node (full 2) (full 2))) ≡ node (full 2) (full 2)
  row₂ = h₂ (full 2)

  row₃ : mirror (mirror (node (full 3) (full 3))) ≡ node (full 3) (full 3)
  row₃ = h₃ (full 3)

  row₄ : mirror (mirror (node (full 4) (full 0))) ≡ node (full 4) (full 0)
  row₄ = h₄ (full 4)

  row₅ : mirror (mirror (node (full 0) (full 1))) ≡ node (full 0) (full 1)
  row₅ = h₁ (full 0)

  row₆ : mirror (mirror (node (full 1) (full 2))) ≡ node (full 1) (full 2)
  row₆ = h₂ (full 1)

  row₇ : mirror (mirror (node (full 2) (full 3))) ≡ node (full 2) (full 3)
  row₇ = h₃ (full 2)

  row₈ : mirror (mirror (node (full 3) (full 0))) ≡ node (full 3) (full 0)
  row₈ = h₄ (full 3)

  row₉ : mirror (mirror (node (full 4) (full 1))) ≡ node (full 4) (full 1)
  row₉ = h₁ (full 4)

  row₁₀ : mirror (mirror (node (full 0) (full 2))) ≡ node (full 0) (full 2)
  row₁₀ = h₂ (full 0)

  row₁₁ : mirror (mirror (node (full 1) (full 3))) ≡ node (full 1) (full 3)
  row₁₁ = h₃ (full 1)

  row₁₂ : mirror (mirror (node (full 2) (full 0))) ≡ node (full 2) (full 0)
  row₁₂ = h₄ (full 2)

  row₁₃ : mirror (mirror (node (full 3) (full 1))) ≡ node (full 3) (full 1)
  row₁₃ = h₁ (full 3)

  row₁₄ : mirror (mirror (node (full 4) (full 2))) ≡ node (full 4) (full 2)
  row₁₄ = h₂ (full 4)

  row₁₅ : mirror (mirror (node (full 0) (full 3))) ≡ node (full 0) (full 3)
  row₁₅ = h₃ (full 0)

  row₁₆ : mirror (mirror (node (full 1) (full 0))) ≡ node (full 1) (full 0)
  row₁₆ = h₄ (full 1)

  row₁₇ : mirror (mirror (node (full 2) (full 1))) ≡ node (full 2) (full 1)
  row₁₇ = h₁ (full 2)

  row₁₈ : mirror (mirror (node (full 3) (full 2))) ≡ node (full 3) (full 2)
  row₁₈ = h₂ (full 3)

  row₁₉ : mirror (mirror (node (full 4) (full 3))) ≡ node (full 4) (full 3)
  row₁₉ = h₃ (full 4)

  row₂₀ : mirror (mirror (node (full 0) (full 0))) ≡ node (full 0) (full 0)
  row₂₀ = h₄ (full 0)

  row₂₁ : mirror (mirror (node (full 1) (full 1))) ≡ node (full 1) (full 1)
  row₂₁ = h₁ (full 1)

  row₂₂ : mirror (mirror (node (full 2) (full 2))) ≡ node (full 2) (full 2)
  row₂₂ = h₂ (full 2)

  row₂₃ : mirror (mirror (node (full 3) (full 3))) ≡ node (full 3) (full 3)
  row₂₃ = h₃ (full 3)

  row₂₄ : mirror (mirror (node (full 4) (full 0))) ≡ node (full 4) (full 0)
  row₂₄ = h₄ (full 4)

  row₂₅ : mirror (mirror (node (full 0) (full 1))) ≡ node (full 0) (full 1)
  row₂₅ = h₁ (full 0)

  row₂₆ : mirror (mirror (node (full 1) (full 2))) ≡ node (full 1) (full 2)
  row₂₆ = h₂ (full 1)

  row₂₇ : mirror (mirror (node (full 2) (full 3))) ≡ node (full 2) (full 3)
  row₂₇ = h₃ (full 2)

  row₂₈ : mirror (mirror (node (full 3) (full 0))) ≡ node (full 3) (full 0)
  row₂₈ = h₄ (full 3)

  row₂₉ : mirror (mirror (node (full 4) (full 1))) ≡ node (full 4) (full 1)
  row₂₉ = h₁ (full 4)

  row₃₀ : mirror (mirror (node (full 0) (full 2))) ≡ node (full 0) (full 2)
  row₃₀ = h₂ (full 0)

  row₃₁ : mirror (mirror (node (full 1) (full 3))) ≡ node (full 1) (full 3)
  row₃₁ = h₃ (full 1)

  row₃₂ : mirror (mirror (node (full 2) (full 0))) ≡ node (full 2) (full 0)
  row₃₂ = h₄ (full 2)
