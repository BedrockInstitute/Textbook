{-# OPTIONS --safe --cubical --guardedness #-}
-- E-3, good: a named helper with a written codomain cases on a variable and
-- carries the equation to the search result; the search result is passed to
-- it as an argument and never abstracted out of a goal.
module Examples.E.E3Good where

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
  go : (t : Tree) → f size ≡ t → P (f size)
  go leaf       e = subst P (sym e) atLeaf
  go (node l r) e = subst P (sym e) (atNode l r)

  test : P (f size)
  test = go (f size) refl
