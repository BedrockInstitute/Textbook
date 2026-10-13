{-# OPTIONS --safe --cubical --guardedness #-}
-- C-1, bad: a lemma states its hypothesis in a second spelling of the formula,
-- `bounded φ`, a syntactic copy that a producer delivered, and its conclusion in
-- the original spelling. The identity proof makes the checker decide that the
-- two evaluations agree, which unfolds the evaluator over both built trees.
module Examples.C.C1Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Formula

-- A syntactic copy of a formula, as a bounding transform would produce it.
bounded : Form → Form
bounded (atom k) = atom k
bounded (φ ∧f ψ) = bounded φ ∧f bounded ψ

size : ℕ
size = 17

module _ (ρ : ℕ → Type) where
  lemma : ⟦ bounded (conj size) ⟧ ρ → ⟦ conj size ⟧ ρ
  lemma x = x
