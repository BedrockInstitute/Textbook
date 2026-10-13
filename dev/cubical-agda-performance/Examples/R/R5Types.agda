{-# OPTIONS --safe --cubical --guardedness #-}
-- R-5, fold of types: the fold of the bad module over a list of the
-- consumers' own types instead of clauses. Unfolding the fold and the list is
-- cheap, and each component then matches syntactically: the fold alone is not
-- what costs.
module Examples.R.R5Types where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Agda.Builtin.List using (List; []; _∷_)
open import Examples.Common.Formula

size : ℕ
size = 16

All : List Type → Type
All []       = Unit
All (A ∷ As) = A × All As

module _ (ρ : ℕ → Type) (h : All (Spec size ρ ∷ Spec size ρ ∷ [])) where
  first : Spec size ρ
  first = fst h

  second : Spec size ρ
  second = fst (snd h)
