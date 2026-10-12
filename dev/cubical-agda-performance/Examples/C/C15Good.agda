{-# OPTIONS --safe --cubical --guardedness #-}
-- C-15, good: the reading is proved once for the tree at a variable depth (a
-- template), where each step unfolds one layer, and the consumers instantiate
-- it at the built tree, where nothing unfolds.
module Examples.C.C15Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Examples.Common.Formula

read : (n : ℕ) (ρ : ℕ → Type) → ⟦ conj n ⟧ ρ → Spec n ρ
read zero    ρ x       = x
read (suc n) ρ (a , b) = read n ρ a , read n ρ b

size : ℕ
size = 16

module _ (ρ : ℕ → Type) where
  use₁ : ⟦ conj size ⟧ ρ → Spec size ρ
  use₁ = read size ρ

  use₂ : ⟦ conj size ⟧ ρ → Spec size ρ
  use₂ = read size ρ

  use₃ : ⟦ conj size ⟧ ρ → Spec size ρ
  use₃ = read size ρ
