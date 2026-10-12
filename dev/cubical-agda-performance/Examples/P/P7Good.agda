{-# OPTIONS --safe --cubical --guardedness #-}
-- P-7, good: the move is made one level lower. Only the tree, the light
-- underlying value, changes, and the value of the heavy type is rebuilt at
-- the target tree by the producer `prod`; no transport runs along a path of
-- heavy types.
module Examples.P.P7Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

module _ (prod : (t : Tree) → Fam t) (x : Fam (full size)) where
  moved : Fam (full′ size)
  moved = prod (full′ size)
