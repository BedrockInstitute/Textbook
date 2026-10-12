{-# OPTIONS --safe --cubical --guardedness #-}
-- R-1, no eta: the bad record with `no-eta-equality`. The field type is still
-- normalized when the record is declared, so switching eta off is no cure.
module Examples.R.R1NoEta where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

record Hyps : Type where
  no-eta-equality
  field
    h : Fam (full size)
