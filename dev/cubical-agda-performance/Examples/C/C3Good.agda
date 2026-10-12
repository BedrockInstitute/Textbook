{-# OPTIONS --safe --cubical --guardedness #-}
-- C-3, good: the environment is spelled out at every use, so the two sides of
-- each comparison are syntactically equal.
module Examples.C.C3Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Formula

size : ℕ
size = 17

module _ (A : Type) where
  read₁ : ⟦ conj size ⟧ (λ _ → A) → ⟦ conj size ⟧ (λ _ → A)
  read₁ x = x

  read₂ : ⟦ conj size ⟧ (λ _ → A) → ⟦ conj size ⟧ (λ _ → A)
  read₂ x = x
