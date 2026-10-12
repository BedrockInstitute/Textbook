{-# OPTIONS --safe --cubical --guardedness #-}
-- A-7, bad: a module with 80 hypotheses in its telescope and 80 definitions.
-- Every stored type and clause carries the whole telescope. In this example the
-- excess appears in the Coverage, Serialization and Typing.TypeSig rows of
-- --profile=internal; DeadCode stays below the profile's threshold.
module Examples.A.A7Bad where

open import Cubical.Foundations.Prelude
open import Examples.Common.Tree

module Wide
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
  (h₆₁ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1))
  (h₆₂ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2))
  (h₆₃ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3))
  (h₆₄ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0))
  (h₆₅ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1))
  (h₆₆ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2))
  (h₆₇ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3))
  (h₆₈ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0))
  (h₆₉ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1))
  (h₇₀ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2))
  (h₇₁ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3))
  (h₇₂ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0))
  (h₇₃ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1))
  (h₇₄ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2))
  (h₇₅ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3))
  (h₇₆ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0))
  (h₇₇ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1))
  (h₇₈ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2))
  (h₇₉ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3))
  (h₈₀ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0))
  where

  d₁ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1)
  d₁ = h₁

  d₂ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2)
  d₂ = h₂

  d₃ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3)
  d₃ = h₃

  d₄ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0)
  d₄ = h₄

  d₅ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1)
  d₅ = h₅

  d₆ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2)
  d₆ = h₆

  d₇ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3)
  d₇ = h₇

  d₈ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0)
  d₈ = h₈

  d₉ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1)
  d₉ = h₉

  d₁₀ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2)
  d₁₀ = h₁₀

  d₁₁ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3)
  d₁₁ = h₁₁

  d₁₂ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0)
  d₁₂ = h₁₂

  d₁₃ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1)
  d₁₃ = h₁₃

  d₁₄ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2)
  d₁₄ = h₁₄

  d₁₅ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3)
  d₁₅ = h₁₅

  d₁₆ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0)
  d₁₆ = h₁₆

  d₁₇ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1)
  d₁₇ = h₁₇

  d₁₈ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2)
  d₁₈ = h₁₈

  d₁₉ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3)
  d₁₉ = h₁₉

  d₂₀ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0)
  d₂₀ = h₂₀

  d₂₁ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1)
  d₂₁ = h₂₁

  d₂₂ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2)
  d₂₂ = h₂₂

  d₂₃ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3)
  d₂₃ = h₂₃

  d₂₄ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0)
  d₂₄ = h₂₄

  d₂₅ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1)
  d₂₅ = h₂₅

  d₂₆ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2)
  d₂₆ = h₂₆

  d₂₇ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3)
  d₂₇ = h₂₇

  d₂₈ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0)
  d₂₈ = h₂₈

  d₂₉ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1)
  d₂₉ = h₂₉

  d₃₀ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2)
  d₃₀ = h₃₀

  d₃₁ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3)
  d₃₁ = h₃₁

  d₃₂ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0)
  d₃₂ = h₃₂

  d₃₃ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1)
  d₃₃ = h₃₃

  d₃₄ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2)
  d₃₄ = h₃₄

  d₃₅ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3)
  d₃₅ = h₃₅

  d₃₆ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0)
  d₃₆ = h₃₆

  d₃₇ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1)
  d₃₇ = h₃₇

  d₃₈ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2)
  d₃₈ = h₃₈

  d₃₉ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3)
  d₃₉ = h₃₉

  d₄₀ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0)
  d₄₀ = h₄₀

  d₄₁ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1)
  d₄₁ = h₄₁

  d₄₂ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2)
  d₄₂ = h₄₂

  d₄₃ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3)
  d₄₃ = h₄₃

  d₄₄ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0)
  d₄₄ = h₄₄

  d₄₅ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1)
  d₄₅ = h₄₅

  d₄₆ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2)
  d₄₆ = h₄₆

  d₄₇ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3)
  d₄₇ = h₄₇

  d₄₈ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0)
  d₄₈ = h₄₈

  d₄₉ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1)
  d₄₉ = h₄₉

  d₅₀ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2)
  d₅₀ = h₅₀

  d₅₁ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3)
  d₅₁ = h₅₁

  d₅₂ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0)
  d₅₂ = h₅₂

  d₅₃ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1)
  d₅₃ = h₅₃

  d₅₄ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2)
  d₅₄ = h₅₄

  d₅₅ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3)
  d₅₅ = h₅₅

  d₅₆ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0)
  d₅₆ = h₅₆

  d₅₇ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1)
  d₅₇ = h₅₇

  d₅₈ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2)
  d₅₈ = h₅₈

  d₅₉ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3)
  d₅₉ = h₅₉

  d₆₀ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0)
  d₆₀ = h₆₀

  d₆₁ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1)
  d₆₁ = h₆₁

  d₆₂ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2)
  d₆₂ = h₆₂

  d₆₃ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3)
  d₆₃ = h₆₃

  d₆₄ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0)
  d₆₄ = h₆₄

  d₆₅ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1)
  d₆₅ = h₆₅

  d₆₆ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2)
  d₆₆ = h₆₆

  d₆₇ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3)
  d₆₇ = h₆₇

  d₆₈ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0)
  d₆₈ = h₆₈

  d₆₉ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1)
  d₆₉ = h₆₉

  d₇₀ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2)
  d₇₀ = h₇₀

  d₇₁ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3)
  d₇₁ = h₇₁

  d₇₂ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0)
  d₇₂ = h₇₂

  d₇₃ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1)
  d₇₃ = h₇₃

  d₇₄ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2)
  d₇₄ = h₇₄

  d₇₅ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3)
  d₇₅ = h₇₅

  d₇₆ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0)
  d₇₆ = h₇₆

  d₇₇ : (t : Tree) → mirror (mirror (node t (full 1))) ≡ node t (full 1)
  d₇₇ = h₇₇

  d₇₈ : (t : Tree) → mirror (mirror (node t (full 2))) ≡ node t (full 2)
  d₇₈ = h₇₈

  d₇₉ : (t : Tree) → mirror (mirror (node t (full 3))) ≡ node t (full 3)
  d₇₉ = h₇₉

  d₈₀ : (t : Tree) → mirror (mirror (node t (full 0))) ≡ node t (full 0)
  d₈₀ = h₈₀
