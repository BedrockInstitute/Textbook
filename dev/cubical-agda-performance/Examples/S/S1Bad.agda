{-# OPTIONS --safe --cubical --guardedness #-}
-- S-1, bad: a heavy construction left transparent. Each consumer passes a
-- value at `P big` where `P (full′ size)` is expected, and every such use makes
-- the checker unfold `big` and compare the two spellings node by node.
module Examples.S.S1Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

big : Tree
big = full size

module Consumers (P : Tree → Type) where
  use₁ : P big → P (full′ size)
  use₁ x = x

  use₂ : P big → P (full′ size)
  use₂ x = x

  use₃ : P big → P (full′ size)
  use₃ x = x
