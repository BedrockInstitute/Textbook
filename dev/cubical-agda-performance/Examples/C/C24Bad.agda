{-# OPTIONS --safe --cubical --guardedness #-}
-- C-24, bad: the step equation of a recursion is proved by `refl` at a
-- concrete argument. `f` is defined by well-founded recursion, transparently,
-- and `refl` runs it through its accessibility proofs.
module Examples.C.C24Bad where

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
size = 11

step-eq : f (suc size) ≡ node (f size) (f size)
step-eq = refl
