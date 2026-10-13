{-# OPTIONS --safe --cubical --guardedness #-}
-- C-12, good: the witness is stated at the shallow index and climbs with the
-- one-step lemma, one application per level, in the consumer's spelling.
module Examples.C.C12Good where

open import Cubical.Foundations.Prelude
open import Examples.Common.Hierarchy

module _ (P : 𝕍 → Type) (step : (d : 𝕍) → P d → P (sucV d)) where
  module _ (x : 𝕍) (base : P x) where
    w : P (sucV (sucV (sucV x)))
    w = step (sucV (sucV x))
          (step (sucV x)
            (step x base))
