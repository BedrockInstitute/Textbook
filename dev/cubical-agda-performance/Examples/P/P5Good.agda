{-# OPTIONS --safe --cubical --guardedness #-}
-- P-5, good: the consumer takes the reading the producer hands over at the
-- consumer's own site, `prod (full′ size)`; nothing is transported.
module Examples.P.P5Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 8

module _ (prod : (t : Tree) → Fam t) where
  there : Fam (full size) → Fam (full′ size)
  there _ = prod (full′ size)
