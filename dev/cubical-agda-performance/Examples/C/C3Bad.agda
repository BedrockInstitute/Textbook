{-# OPTIONS --safe --cubical --guardedness #-}
-- C-3, bad: the environment has a private abbreviation `ρ`, while the
-- hypotheses write it out. Each comparison of `⟦ φ ⟧ ρ` with the expanded
-- `⟦ φ ⟧ (λ _ → A)` unfolds the evaluator over the whole tree on both sides.
module Examples.C.C3Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Formula

size : ℕ
size = 17

module _ (A : Type) where
  private
    ρ : ℕ → Type
    ρ _ = A

  read₁ : ⟦ conj size ⟧ (λ _ → A) → ⟦ conj size ⟧ ρ
  read₁ x = x

  read₂ : ⟦ conj size ⟧ ρ → ⟦ conj size ⟧ (λ _ → A)
  read₂ x = x
