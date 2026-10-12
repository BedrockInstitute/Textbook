{-# OPTIONS --safe --cubical --guardedness #-}
-- A-11, demonstration: one of the three declarations of A11Bad, alone in its
-- process.
module Examples.A.A11Good where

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
