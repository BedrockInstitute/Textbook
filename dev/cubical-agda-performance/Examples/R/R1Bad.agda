{-# OPTIONS --safe --cubical --guardedness #-}
-- R-1, bad: a record whose field type names a computing family at a concrete
-- tree. Declaring the record, with no use at all, normalizes the field type:
-- the positivity check of a record walks its field types, and `Fam (full size)`
-- normalizes to a product with 2^size factors.
module Examples.R.R1Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

record Hyps : Type where
  field
    h : Fam (full size)
