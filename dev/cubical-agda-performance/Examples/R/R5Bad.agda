{-# OPTIONS --safe --cubical --guardedness #-}
-- R-5, bad: the hypotheses are stored as a fold over a clause list, the
-- conjunction of the evaluated clauses. Each consumer states its component in
-- its own spelling, `Spec size ρ`, so checking its type unfolds the fold, the
-- list and the evaluator at the built clause.
module Examples.R.R5Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Agda.Builtin.List using (List; []; _∷_)
open import Examples.Common.Formula

size : ℕ
size = 16

All : List Form → (ℕ → Type) → Type
All []       ρ = Unit
All (φ ∷ φs) ρ = ⟦ φ ⟧ ρ × All φs ρ

clauses : List Form
clauses = conj size ∷ conj size ∷ []

module _ (ρ : ℕ → Type) (h : All clauses ρ) where
  first : Spec size ρ
  first = fst h

  second : Spec size ρ
  second = fst (snd h)
