{-# OPTIONS --safe --cubical --guardedness #-}
-- S-5, bad: a function defined by well-founded recursion, left transparent.
-- A consumer that compares it with a structural definition at a concrete
-- argument re-runs the recursion through the accessibility proofs at every
-- node.
module Examples.S.S5Bad where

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

check : f size ≡ full size
check = refl
