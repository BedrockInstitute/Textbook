{-# OPTIONS --safe --cubical --guardedness #-}
-- E-5, bad: a function split by pattern-matching clauses on a numeral index
-- whose later argument's type computes on the index: in the `suc m` clause the
-- member type of `# (suc m)` unfolds into the union presentation of the tower
-- step (Examples/Common/Hierarchy.agda).
module Examples.E.E5Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Examples.Common.Hierarchy

module _ (Q : (k : ℕ) → Pres (# k) → Type)
         (q₀ : (x : Pres (# zero)) → Q zero x)
         (qₛ : (m : ℕ) (x : Pres (sucV (# m))) → Q (suc m) x) where
  f : (k : ℕ) (x : Pres (# k)) → Q k x
  f zero    x = q₀ x
  f (suc m) x = qₛ m x
