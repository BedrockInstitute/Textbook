{-# OPTIONS --safe --cubical --guardedness #-}
-- C-14, bad: transparent numerals that compute into the hierarchy. A consumer
-- states its fact with a literal chain of tower steps over the empty set, and
-- the conversion with the numeral `# 3` unfolds both towers level by level.
module Examples.C.C14Bad where

open import Cubical.Foundations.Prelude
open import Examples.Common.Hierarchy

module _ (P : 𝕍 → Type) where
  use : P (# 3) → P (sucV (sucV (sucV ∅)))
  use h = h
