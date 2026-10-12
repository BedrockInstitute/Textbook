{-# OPTIONS --safe --cubical --guardedness #-}
-- C-12, bad: a deep witness is obtained from a lemma about `iter n`, proved by
-- induction on n, and stated in the chain spelling the consumer needs. The
-- lemma delivers `P (iter 3 sucV x)`, and the conversion against
-- `P (sucV (sucV (sucV x)))` unfolds the tower at every level.
module Examples.C.C12Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Examples.Common.Hierarchy

module _ (P : 𝕍 → Type) (step : (d : 𝕍) → P d → P (sucV d)) where
  deep : (n : ℕ) (x : 𝕍) → P x → P (iter n sucV x)
  deep zero    x b = b
  deep (suc n) x b = step (iter n sucV x) (deep n x b)

  module _ (x : 𝕍) (base : P x) where
    w : P (sucV (sucV (sucV x)))
    w = deep 3 x base
