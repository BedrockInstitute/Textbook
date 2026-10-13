{-# OPTIONS --safe --cubical --guardedness #-}
-- R-4, bad: a data type declared inside a module whose parameter has a heavy
-- type. The constructor argument `v ≡ v` names only a variable, but its type
-- carries `Fam (full size)`, and the positivity check normalizes it into a
-- product with 2^size factors.
module Examples.R.R4Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

module _ (v : Fam (full size)) where
  data Loop : Type where
    loop : v ≡ v → Loop
