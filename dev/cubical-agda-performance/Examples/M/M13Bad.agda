{-# OPTIONS --safe --cubical --guardedness #-}
-- M-13, bad: eight per-row frames, each a hand-written copy of the same
-- telescope and row type. Checking `x ≡ y` compares the two spellings of the
-- presentation, so every copy pays that conversion twice.
module Examples.M.M13Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 16

module Row₁ (x : Fam (full size)) (y : Fam (full′ size)) (h : x ≡ y) where
  row : x ≡ y
  row = h

module Row₂ (x : Fam (full size)) (y : Fam (full′ size)) (h : x ≡ y) where
  row : x ≡ y
  row = h

module Row₃ (x : Fam (full size)) (y : Fam (full′ size)) (h : x ≡ y) where
  row : x ≡ y
  row = h

module Row₄ (x : Fam (full size)) (y : Fam (full′ size)) (h : x ≡ y) where
  row : x ≡ y
  row = h

module Row₅ (x : Fam (full size)) (y : Fam (full′ size)) (h : x ≡ y) where
  row : x ≡ y
  row = h

module Row₆ (x : Fam (full size)) (y : Fam (full′ size)) (h : x ≡ y) where
  row : x ≡ y
  row = h

module Row₇ (x : Fam (full size)) (y : Fam (full′ size)) (h : x ≡ y) where
  row : x ≡ y
  row = h

module Row₈ (x : Fam (full size)) (y : Fam (full′ size)) (h : x ≡ y) where
  row : x ≡ y
  row = h
