{-# OPTIONS --safe --cubical --guardedness #-}
-- C-2, good: the same statement, climbing one step per level in the spelling of
-- the statement. Each step meets `sucV (iter n sucV x)` against
-- `iter (suc n) sucV x`, which agree after one unfolding of `iter`.
module Examples.C.C2Good where

open import Cubical.Foundations.Prelude
open import Examples.Common.Hierarchy

module _ (P : 𝕍 → Type) (step : (d : 𝕍) → P d → P (sucV d)) (x : 𝕍) (base : P x) where
  lemma : P (iter 3 sucV x)
  lemma = step (iter 2 sucV x) (step (iter 1 sucV x) (step (iter 0 sucV x) base))
