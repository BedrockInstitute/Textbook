{-# OPTIONS --safe --cubical --guardedness #-}
-- C-6, bad: the fact is stated in a hand-written shape, `Spec size ρ`, while
-- its proof delivers the evaluator's own output `⟦ conj size ⟧ ρ`. The
-- conversion between the two unfolds both over the whole tree.
module Examples.C.C6Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Examples.Common.Formula

-- The evaluator delivers a value at every formula, by recursion on syntax.
module _ (ρ : ℕ → Type) (val : (k : ℕ) → ρ k) where
  all : (φ : Form) → ⟦ φ ⟧ ρ
  all (atom k) = val k
  all (φ ∧f ψ) = all φ , all ψ

  size : ℕ
  size = 17

  fact : Spec size ρ
  fact = all (conj size)
