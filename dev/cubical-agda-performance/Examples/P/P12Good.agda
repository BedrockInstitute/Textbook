{-# OPTIONS --safe --cubical --guardedness #-}
-- P-12, good: the same statement with the tower step sealed where it is born
-- (S-1, S-9). `iter 3 sucVₛ x` unfolds to `sucVₛ (sucVₛ (sucVₛ x))` and the
-- sealed steps then agree syntactically; no member type is unfolded.
module Examples.P.P12Good where

open import Cubical.Foundations.Prelude
open import Examples.Common.Hierarchy

opaque
  sucVₛ : 𝕍 → 𝕍
  sucVₛ = sucV

module _ (x : 𝕍) where
  keep : Pres (sucVₛ (sucVₛ (sucVₛ x))) → Pres (iter 3 sucVₛ x)
  keep m = m
