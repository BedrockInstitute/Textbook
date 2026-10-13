{-# OPTIONS --safe --cubical --guardedness #-}
-- S-2, good: the whole pair is sealed where it is built, and only the
-- projection equation that consumers need is exported.
module Examples.S.S2Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Examples.Common.Tree

size : ℕ
size = 18

opaque
  element : Σ ℕ (λ _ → Tree)
  element = size , full size

  element-snd : snd element ≡ full′ size
  element-snd = full≡full′ size

module Consumers (P : Tree → Type) where
  use₁ : P (snd element) → P (full′ size)
  use₁ = subst P element-snd

  use₂ : P (snd element) → P (full′ size)
  use₂ = subst P element-snd

  use₃ : P (snd element) → P (full′ size)
  use₃ = subst P element-snd
