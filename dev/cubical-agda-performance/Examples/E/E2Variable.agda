{-# OPTIONS --safe --cubical --guardedness #-}
-- E-2, variable: the same goal, and a `with` on a variable instead of on a
-- computed decision. The generalization step still normalizes the goal, so a
-- `with` on a variable is cheap only when the goal is.
module Examples.E.E2Variable where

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
  pick : Bool → Fam (full size)
  pick b with b
  ... | true  = yes
  ... | false = no
