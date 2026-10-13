{-# OPTIONS --safe --cubical --guardedness #-}
-- C-24, good: the computation law of the recursion, proved once by the library
-- at a variable argument, gives the step equation.
module Examples.C.C24Good where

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

f-eq : (n : ℕ) → f n ≡ step n (λ m _ → f m)
f-eq = WFI.induction-compute <-wellfounded step

size : ℕ
size = 11

step-eq : f (suc size) ≡ node (f size) (f size)
step-eq = f-eq (suc size)
