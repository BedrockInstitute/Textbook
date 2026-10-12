{-# OPTIONS --safe --cubical --guardedness #-}
-- C-6, good: the fact is stated in the shape the evaluator delivers, so no
-- conversion is needed.
module Examples.C.C6Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Examples.Common.Formula

module _ (ρ : ℕ → Type) (val : (k : ℕ) → ρ k) where
  all : (φ : Form) → ⟦ φ ⟧ ρ
  all (atom k) = val k
  all (φ ∧f ψ) = all φ , all ψ

  size : ℕ
  size = 17

  fact : ⟦ conj size ⟧ ρ
  fact = all (conj size)
