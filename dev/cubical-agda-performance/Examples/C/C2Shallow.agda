{-# OPTIONS --safe --cubical --guardedness #-}
-- C-2, a third form: the bad form of `C2Bad` one level shallower. The
-- statement names `iter 2 sucV x` and the proof produces
-- `sucV (sucV x)`; at this depth the mismatch costs almost nothing.
module Examples.C.C2Shallow where

open import Cubical.Foundations.Prelude
open import Examples.Common.Hierarchy

module _ (P : 𝕍 → Type) (step : (d : 𝕍) → P d → P (sucV d)) (x : 𝕍) (base : P x) where
  lemma : P (iter 2 sucV x)
  lemma = step (sucV x) (step x base)
