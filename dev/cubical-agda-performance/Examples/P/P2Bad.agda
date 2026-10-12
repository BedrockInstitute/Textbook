{-# OPTIONS --safe --cubical --guardedness #-}
-- P-2, bad: a path lambda applies a transparent heavy operator to a path.
-- The boundary check compares `op (p i0)` with the stated endpoint
-- `op (full size)`. The arguments differ syntactically, so Agda unfolds `op` on
-- both sides, and its weak head normal form evaluates the leaf count of the
-- concrete tree down to its last unary digit.
module Examples.P.P2Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Unit
open import Cubical.Data.Empty using (⊥)
open import Examples.Common.Tree

Even : ℕ → Type
Even zero          = Unit
Even (suc zero)    = ⊥
Even (suc (suc n)) = Even n

size : ℕ
size = 18

op : Tree → Type
op t = Even (leaves t)

module _ (p : full size ≡ full size) where
  path : op (full size) ≡ op (full size)
  path = λ i → op (p i)
