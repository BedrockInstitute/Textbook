{-# OPTIONS --safe --cubical --guardedness #-}
-- E-4, good: the component is read by a projection at the use site. The goal
-- stays as written and nothing is normalized.
module Examples.E.E4Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Examples.Common.Tree

Fam : Tree → Type
Fam leaf       = Unit
Fam (node l r) = Fam l × Fam r

size : ℕ
size = 16

module _ (g : (t : Tree) → Fam t × Fam t) where
  first : Fam (full size)
  first = fst (g (full size))
