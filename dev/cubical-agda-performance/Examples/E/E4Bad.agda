{-# OPTIONS --safe --cubical --guardedness #-}
-- E-4, bad: a pair is destructured by a `with` pattern. The generalization
-- step normalizes the goal and the type of the scrutinee, both of which name
-- the computing family at the concrete tree.
module Examples.E.E4Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Examples.Common.Tree

Fam : Tree → Type
Fam leaf       = Unit
Fam (node l r) = Fam l × Fam r

size : ℕ
size = 16

module _ (g : (t : Tree) → Fam t × Fam t) where
  first : Fam (full size)
  first with g (full size)
  ... | (a , b) = a
