{-# OPTIONS --safe --cubical --guardedness #-}
-- E-5, good: the same function through the library eliminator with an
-- explicit motive; there are no clauses to elaborate or cover.
module Examples.E.E5Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat as ℕ using (ℕ; zero; suc)
open import Examples.Common.Hierarchy

module _ (Q : (k : ℕ) → Pres (# k) → Type)
         (q₀ : (x : Pres (# zero)) → Q zero x)
         (qₛ : (m : ℕ) (x : Pres (sucV (# m))) → Q (suc m) x) where
  f : (k : ℕ) (x : Pres (# k)) → Q k x
  f = ℕ.elim {A = λ k → (x : Pres (# k)) → Q k x} q₀ (λ m _ → qₛ m)
