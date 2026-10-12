{-# OPTIONS --safe --cubical --guardedness #-}
-- E-2, sealed: the same `with` on the computed decision, with the goal sealed
-- as one opaque name. The generalization step cannot unfold the name, so it
-- normalizes nothing heavy.
module Examples.E.E2Sealed where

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

opaque
  Goal : Type
  Goal = Fam (full size)

module _ (dec : Tree → Bool) (yes no : Goal) where
  pick : Goal
  pick with dec (full size)
  ... | true  = yes
  ... | false = no
