{-# OPTIONS --safe --cubical --guardedness #-}
-- C-2, a partial fix (X-8): the bad form of `C2Bad` with one of its three
-- steps respelled. The innermost step now climbs at `iter 0 sucV x`, but the
-- outer steps still produce the explicit chain, so the result
-- `P (sucV (sucV (sucV x)))` meets the statement `P (iter 3 sucV x)` as before
-- and the conversion keeps its full depth.
module Examples.C.C2Half where

open import Cubical.Foundations.Prelude
open import Examples.Common.Hierarchy

module _ (P : 𝕍 → Type) (step : (d : 𝕍) → P d → P (sucV d)) (x : 𝕍) (base : P x) where
  lemma : P (iter 3 sucV x)
  lemma = step (sucV (sucV x)) (step (sucV x) (step (iter 0 sucV x) base))
