{-# OPTIONS --safe --cubical --guardedness #-}
-- A-11, demonstration: three memory-heavy declarations in one process. Each
-- positivity check normalizes a type with 2^size factors. The peak resident
-- memory of the run is the high-water mark of the whole process, here set by
-- the heaviest declaration; compare A11Good, which holds one of the three.
module Examples.A.A11Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Examples.Common.Tree

Fam : Tree → Type
Fam leaf       = Unit
Fam (node l r) = Fam l × Fam r

size : ℕ
size = 18

data D₁ : Type where
  c₁ : Fam (full size) → D₁

data D₂ : Type where
  c₂ : Fam (full′ size) → D₂

data D₃ : Type where
  c₃ : Fam (mirror (full size)) → D₃
