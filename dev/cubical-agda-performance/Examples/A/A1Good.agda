{-# OPTIONS --safe --cubical --guardedness #-}
-- A-1, good: the same statement, obtained by applying a lemma proved at a
-- variable depth. Its type matches the goal syntactically, so nothing unfolds.
module Examples.A.A1Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

agree : full size ≡ full′ size
agree = full≡full′ size
