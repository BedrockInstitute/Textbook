{-# OPTIONS --safe --cubical --guardedness #-}
-- S-10, good: the seal is the barrier. One definition, one specification, and
-- no classical assumption in the data.
module Examples.S.S10Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

opaque
  barrier : Tree
  barrier = full size

  barrier-spec : barrier ≡ full′ size
  barrier-spec = full≡full′ size
