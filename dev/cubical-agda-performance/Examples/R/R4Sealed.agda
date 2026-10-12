{-# OPTIONS --safe --cubical --guardedness #-}
-- R-4, sealed: the bad declaration with the heavy type sealed first, so that
-- the positivity check sees only the opaque name `Big`.
module Examples.R.R4Sealed where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

opaque
  Big : Type
  Big = Fam (full size)

module _ (v : Big) where
  data Loop : Type where
    loop : v ≡ v → Loop
