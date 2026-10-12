{-# OPTIONS --safe --cubical --guardedness #-}
-- R-1, good: the same hypothesis as a module parameter. Its type is
-- elaborated once and then held as an atom.
module Examples.R.R1Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

module _ (h : Fam (full size)) where
  use : Fam (full size)
  use = h
