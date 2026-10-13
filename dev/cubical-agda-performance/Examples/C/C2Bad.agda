{-# OPTIONS --safe --cubical --guardedness #-}
-- C-2, bad: the statement names the stage as the iterate `iter 3 sucV x`, and
-- the proof climbs with the explicit chain `sucV (sucV x)`, so the last step
-- produces `P (sucV (sucV (sucV x)))`. The conversion between the two spellings
-- unfolds the tower's presentation on both sides at every level; its cost
-- multiplies with each level, even at a variable x.
module Examples.C.C2Bad where

open import Cubical.Foundations.Prelude
open import Examples.Common.Hierarchy

module _ (P : 𝕍 → Type) (step : (d : 𝕍) → P d → P (sucV d)) (x : 𝕍) (base : P x) where
  lemma : P (iter 3 sucV x)
  lemma = step (sucV (sucV x)) (step (sucV x) (step x base))
