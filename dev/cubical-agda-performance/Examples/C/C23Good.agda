{-# OPTIONS --safe --cubical --guardedness #-}
-- C-23, good: the value is a direct term; the decision stays inside proofs of
-- propositions about it (here, none is needed).
module Examples.C.C23Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Examples.Common.Tree

size : ℕ
size = 18

selected : Tree
selected = full size

module _ (P : Tree → Type) where
  use : P selected → P (full size)
  use h = h
