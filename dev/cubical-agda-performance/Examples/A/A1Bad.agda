{-# OPTIONS --safe --cubical --guardedness #-}
-- A-1, bad: a statement about a concrete depth, proved by `refl`. Conversion
-- unfolds both spellings at the concrete argument and compares every node.
module Examples.A.A1Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

agree : full size ≡ full′ size
agree = refl
