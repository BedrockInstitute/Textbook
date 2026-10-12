{-# OPTIONS --safe --cubical --guardedness #-}
-- R-4, good: the data type is declared at top level over an abstract type
-- parameter and applied to the heavy type outside, so the positivity check
-- sees only the variable `A`.
module Examples.R.R4Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

data Loop (A : Type) (v : A) : Type where
  loop : v ≡ v → Loop A v

module _ (v : Fam (full size)) where
  LoopHere : Type
  LoopHere = Loop (Fam (full size)) v
