{-# OPTIONS --safe --cubical --guardedness #-}
-- C-4, good: the obligation is written in the spelling that the definition of
-- `full` produces, so one unfolding makes the two sides syntactically equal.
module Examples.C.C4Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Examples.Common.Tree

size : ℕ
size = 17

module _ (P : Tree → Type) where
  bridge : P (full (suc size)) → P (node (full size) (full size))
  bridge x = x
