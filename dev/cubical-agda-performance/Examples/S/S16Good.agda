{-# OPTIONS --safe --cubical --guardedness #-}
-- S-16, good: the same consumers with the seal removed. Each conversion
-- unfolds `big` once and then matches syntactically, so the transparent
-- version costs the same as the sealed one, and the seal can go.
module Examples.S.S16Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

big : Tree
big = full size

module Consumers (P : Tree → Type) where
  use₁ : P big → P (full size)
  use₁ x = x

  use₂ : P big → P (full size)
  use₂ x = x

  use₃ : P big → P (full size)
  use₃ x = x
