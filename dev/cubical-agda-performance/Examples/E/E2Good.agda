{-# OPTIONS --safe --cubical --guardedness #-}
-- E-2, good: the decision is computed as a value and passed to a helper that
-- pattern-matches on it. Nothing is abstracted out of the goal.
module Examples.E.E2Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Bool
open import Examples.Common.Tree

Fam : Tree → Type
Fam leaf       = Unit
Fam (node l r) = Fam l × Fam r

size : ℕ
size = 16

module _ (dec : Tree → Bool) (yes no : Fam (full size)) where
  go : Bool → Fam (full size)
  go true  = yes
  go false = no

  pick : Fam (full size)
  pick = go (dec (full size))
