{-# OPTIONS --safe --cubical --guardedness #-}
-- C-13, good: the same induction on k with the index `k + m`, so each step's
-- index is the plain successor `suc (k + m)` and no transport is needed.
module Examples.C.C13Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat

module _ (F : ℕ → Type) (up : (n : ℕ) → F n → F (suc n)) where
  reach : (m k : ℕ) → F m → F (k + m)
  reach m zero    x = x
  reach m (suc k) x = up (k + m) (reach m k x)
