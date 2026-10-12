{-# OPTIONS --safe --cubical --guardedness #-}
-- E-13, good: the supplier's hypothesis takes the truncated existence
-- directly, so the truncation is eliminated once, by whoever supplies the
-- hypothesis, and each consumer is a one-token application.
module Examples.E.E13Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Examples.Common.Tree

module _ (x : Tree) (C : Type) (isPropC : isProp C)
         (step : ∥ Σ ℕ (λ n → x ≡ full n) ∥₁ → C) where
  Reach : Type
  Reach = ∥ Σ ℕ (λ n → x ≡ full n) ∥₁

  use₁ use₂ use₃ use₄ use₅ use₆ : Reach → C
  use₁ = step
  use₂ = step
  use₃ = step
  use₄ = step
  use₅ = step
  use₆ = step
