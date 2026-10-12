{-# OPTIONS --safe --cubical --guardedness #-}
-- P-2, good: the same path lambda with the operator sealed. `op` is stuck on
-- both sides of the boundary check, so Agda compares the arguments `p i0` and
-- `full size`, which agree after one reduction of the path.
module Examples.P.P2Good where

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

opaque
  op : Tree → Type
  op t = Even (leaves t)

module _ (p : full size ≡ full size) where
  path : op (full size) ≡ op (full size)
  path = λ i → op (p i)
