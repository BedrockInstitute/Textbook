{-# OPTIONS --safe --cubical --guardedness #-}
-- P-12, bad: a statement compares the member types of two spellings of one
-- stage of the tower: a member of `sucV (sucV (sucV x))` read as a member of
-- `iter 3 sucV x`. The conversion unfolds both member types into their
-- presentations, one set quotient per construction layer, even at a variable
-- base `x`.
module Examples.P.P12Bad where

open import Cubical.Foundations.Prelude
open import Examples.Common.Hierarchy

module _ (x : 𝕍) where
  keep : Pres (sucV (sucV (sucV x))) → Pres (iter 3 sucV x)
  keep m = m
