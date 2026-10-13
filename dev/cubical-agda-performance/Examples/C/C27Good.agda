{-# OPTIONS --safe --cubical --guardedness #-}
-- C-27, good: the pair is built by hand, so its first projection reduces
-- immediately; the equivalence is kept for where an equivalence is needed.
module Examples.C.C27Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Examples.Common.Tree

toS : Tree → Σ Tree (λ _ → Unit)
toS t = t , tt

size : ℕ
size = 18

module _ (P : Tree → Type) where
  use : P (fst (toS (full size))) → P (full size)
  use h = h
