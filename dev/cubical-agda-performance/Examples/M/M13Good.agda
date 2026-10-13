{-# OPTIONS --safe --cubical --guardedness #-}
-- M-13, good: one frame holds the telescope once, names the rows' goal once,
-- and states each row as one line of a body generic in the row tag. Every
-- written `x ≡ y` compares the two spellings, so the frame writes it twice
-- (telescope and goal) where the per-row copies write it sixteen times.
module Examples.M.M13Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 16

module Frame (x : Fam (full size)) (y : Fam (full′ size)) (h : x ≡ y) where
  Goal : Type
  Goal = x ≡ y

  row : ℕ → Goal
  row _ = h

  row₁ : Goal
  row₁ = row 1

  row₂ : Goal
  row₂ = row 2

  row₃ : Goal
  row₃ = row 3

  row₄ : Goal
  row₄ = row 4

  row₅ : Goal
  row₅ = row 5

  row₆ : Goal
  row₆ = row 6

  row₇ : Goal
  row₇ = row 7

  row₈ : Goal
  row₈ = row 8
