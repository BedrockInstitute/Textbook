{-# OPTIONS --safe --cubical --guardedness #-}
-- R-1, parameter: the record is declared over a variable tree and applied to
-- the concrete tree outside. Its field type `Fam t` names only a variable, so
-- declaring the record normalizes nothing heavy.
module Examples.R.R1Param where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

record Hyps (t : Tree) : Type where
  field
    h : Fam t

HypsHere : Type
HypsHere = Hyps (full size)
