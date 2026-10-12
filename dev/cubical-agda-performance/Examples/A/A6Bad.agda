{-# OPTIONS --safe --cubical --guardedness #-}
-- A-6, bad: a constructor argument type names a computing family at a concrete
-- tree. The positivity checker normalizes `Fam (full size)` into a product
-- with 2^size factors. The cost is invisible to --profile=definitions and
-- appears as Positivity in --profile=internal.
module Examples.A.A6Bad where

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

data D : Type where
  c : Fam (full size) → D
