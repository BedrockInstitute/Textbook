{-# OPTIONS --safe --cubical --guardedness #-}
-- A-6, good: the data type is declared over an abstract type parameter, so the
-- positivity checker sees only a variable; the heavy type is supplied at use.
module Examples.A.A6Good where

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

data Wrap (X : Type) : Type where
  c : X → Wrap X

D : Type
D = Wrap (Fam (full size))
