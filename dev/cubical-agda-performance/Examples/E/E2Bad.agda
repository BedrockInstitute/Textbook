{-# OPTIONS --safe --cubical --guardedness #-}
-- E-2, bad: `with` abstracts a decision out of a goal that names a computing
-- family at a concrete tree. The goal does not even mention the decision, but
-- the generalization step normalizes it, and `Fam (full size)` normalizes to a
-- product with one factor per leaf.
module Examples.E.E2Bad where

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
  pick : Fam (full size)
  pick with dec (full size)
  ... | true  = yes
  ... | false = no
