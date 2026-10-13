{-# OPTIONS --safe --cubical --guardedness #-}
-- C-13, bad: an induction on k whose index is `m + k`. Since `_+_` recurses on
-- its first argument, the step's index `m + suc k` is not a syntactic
-- successor, and every step transports along `+-suc` to match.
module Examples.C.C13Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat

module _ (F : ℕ → Type) (up : (n : ℕ) → F n → F (suc n)) where
  reach : (m k : ℕ) → F m → F (m + k)
  reach m zero    x = subst F (sym (+-zero m)) x
  reach m (suc k) x = subst F (sym (+-suc m k)) (up (m + k) (reach m k x))
