{-# OPTIONS --safe --cubical --guardedness #-}
-- S-9, bad: four transparent layers of an iterated operation are exposed in a
-- conversion. Unfolding them makes 2^4 = 16 copies of the inner comparison,
-- so the cost of the inner conversion is paid sixteen times.
module Examples.S.S9Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

grow : Tree → Tree
grow t = node t t

grow⁴ : Tree → Tree
grow⁴ t = grow (grow (grow (grow t)))

size : ℕ
size = 14

module _ (P : Tree → Type) (h : P (grow⁴ (full size))) where
  use : P (grow⁴ (full′ size))
  use = h
