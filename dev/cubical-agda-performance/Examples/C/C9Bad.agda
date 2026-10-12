{-# OPTIONS --safe --cubical --guardedness #-}
-- C-9, bad: the statement is made at the concrete tree, and its one-line proof
-- relies on computation: `mirror (mirror (full size))` must be normalized and
-- compared with `full size`.
module Examples.C.C9Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

module _ (P : Tree → Type) where
  use : P (full size) → P (mirror (mirror (full size)))
  use h = h
