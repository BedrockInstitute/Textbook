{-# OPTIONS --safe --cubical --guardedness #-}
-- C-28, bad: a delivered result is retyped by hand in a clean content type.
-- Each projection to `Spec size ρ` makes the checker read the delivered value
-- through the evaluator and unfold the built tree.
module Examples.C.C28Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Examples.Common.Formula

size : ℕ
size = 16

module _ (ρ : ℕ → Type) (val : (k : ℕ) → ρ k) where
  all : (φ : Form) → ⟦ φ ⟧ ρ
  all (atom k) = val k
  all (φ ∧f ψ) = all φ , all ψ

  delivered : ⟦ conj size ⟧ ρ
  delivered = all (conj size)

  content₁ : Spec size ρ
  content₁ = delivered

  content₂ : Spec size ρ
  content₂ = delivered
