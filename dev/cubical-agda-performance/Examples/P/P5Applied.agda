{-# OPTIONS --safe --cubical --guardedness #-}
-- P-5, applied: the `subst` of `P5Bad` applied to its argument. The
-- equation's endpoints are solved from the equation itself, and nothing is
-- inverted.
module Examples.P.P5Applied where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 8

there : Fam (full size) → Fam (full′ size)
there v = subst Fam (full≡full′ size) v
