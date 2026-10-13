{-# OPTIONS --safe --cubical --guardedness #-}
-- C-28, good: the consumers route through a formula-level reading, proved once
-- at a variable depth, and reuse the delivered body unchanged.
module Examples.C.C28Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Examples.Common.Formula

read : (n : ℕ) (ρ : ℕ → Type) → ⟦ conj n ⟧ ρ → Spec n ρ
read zero    ρ x       = x
read (suc n) ρ (a , b) = read n ρ a , read n ρ b

size : ℕ
size = 16

module _ (ρ : ℕ → Type) (val : (k : ℕ) → ρ k) where
  all : (φ : Form) → ⟦ φ ⟧ ρ
  all (atom k) = val k
  all (φ ∧f ψ) = all φ , all ψ

  delivered : ⟦ conj size ⟧ ρ
  delivered = all (conj size)

  content₁ : Spec size ρ
  content₁ = read size ρ delivered

  content₂ : Spec size ρ
  content₂ = read size ρ delivered
