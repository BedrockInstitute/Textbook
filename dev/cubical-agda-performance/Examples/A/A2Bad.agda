{-# OPTIONS --safe --cubical --guardedness --no-syntactic-equality #-}
-- A-2, bad: the syntactic-equality shortcut is switched off for this module.
-- Both sides of the path are the same term, but the checker now normalizes
-- them and compares every node.
module Examples.A.A2Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

same : full size ≡ full size
same = refl
