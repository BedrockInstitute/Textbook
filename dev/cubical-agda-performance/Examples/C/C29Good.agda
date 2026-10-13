{-# OPTIONS --safe --cubical --guardedness #-}
-- C-29, good: the statements take the stage A as an ordinary term argument of
-- the family they are about; no evaluator reads it from a slot.
module Examples.C.C29Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Formula

size : ℕ
size = 16

Holds : Type → Type
Holds A = Spec size (λ _ → A)

module _ (A : Type) where
  at₁ : Holds A → Spec size (λ _ → A)
  at₁ x = x

  at₂ : Spec size (λ _ → A) → Holds A
  at₂ x = x
