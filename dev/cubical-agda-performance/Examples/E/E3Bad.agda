{-# OPTIONS --safe --cubical --guardedness #-}
-- E-3, bad: a `with` on the result of a transparent function defined by
-- well-founded recursion (the engine of S-5). The goal names the search
-- result, so the generalization step runs the recursion through the
-- accessibility proofs to the leaves, although the branches are trivial.
module Examples.E.E3Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Induction.WellFounded
open import Examples.Common.Tree

step : (n : ℕ) → ((m : ℕ) → m < n → Tree) → Tree
step zero    rec = leaf
step (suc n) rec = node (rec n ≤-refl) (rec n ≤-refl)

f : ℕ → Tree
f = WFI.induction <-wellfounded step

size : ℕ
size = 12

module _ (P : Tree → Type) (atLeaf : P leaf) (atNode : (l r : Tree) → P (node l r)) where
  test : P (f size)
  test with f size
  ... | leaf     = atLeaf
  ... | node l r = atNode l r
