{-# OPTIONS --safe --cubical --guardedness #-}
-- C-4, bad: a bridge between `full (suc size)` and a node of two `full′ size`
-- subtrees. After one unfolding of `full` the heads agree, but the arguments
-- `full size` and `full′ size` are not syntactically equal, so the checker
-- unfolds them to the leaves.
module Examples.C.C4Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Examples.Common.Tree

size : ℕ
size = 17

module _ (P : Tree → Type) where
  bridge : P (full (suc size)) → P (node (full′ size) (full′ size))
  bridge x = x
