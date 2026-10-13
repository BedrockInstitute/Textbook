{-# OPTIONS --safe --cubical --guardedness #-}
-- A-2, good: the default options. The two sides are syntactically equal, so
-- the conversion succeeds without unfolding `full`.
module Examples.A.A2Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

same : full size ≡ full size
same = refl
