{-# OPTIONS --safe --cubical --guardedness #-}
-- S-2, bad: an element travels as a pair of a small index and a heavy
-- component, and only the index is sealed. The consumers still unfold the
-- heavy component, so the seal changes nothing.
module Examples.S.S2Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Examples.Common.Tree

size : ℕ
size = 18

opaque
  index : ℕ
  index = size

element : Σ ℕ (λ _ → Tree)
element = index , full size

module Consumers (P : Tree → Type) where
  use₁ : P (snd element) → P (full′ size)
  use₁ x = x

  use₂ : P (snd element) → P (full′ size)
  use₂ x = x

  use₃ : P (snd element) → P (full′ size)
  use₃ x = x
