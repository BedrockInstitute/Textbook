{-# OPTIONS --safe --cubical --guardedness #-}
-- R-5, good: the same hypotheses hand-written as a right-nested conjunction in
-- the consumers' spelling. Each consumer's type matches its component
-- syntactically.
module Examples.R.R5Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Examples.Common.Formula

size : ℕ
size = 16

Hyps : (ℕ → Type) → Type
Hyps ρ = Spec size ρ × Spec size ρ

module _ (ρ : ℕ → Type) (h : Hyps ρ) where
  first : Spec size ρ
  first = fst h

  second : Spec size ρ
  second = snd h
