{-# OPTIONS --safe --cubical --guardedness #-}
-- S-6, good: the read lemma absorbs the last layer and ends at the consumers'
-- form. It is proved at a variable, so the extra layer costs nothing, and the
-- consumers are unchanged.
module Examples.S.S6Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

opaque
  γ : ℕ → Tree
  γ = full

  γ-compute : (n : ℕ) → γ n ≡ full′ n
  γ-compute n = full≡full′ n

size : ℕ
size = 18

module Consumers (P : Tree → Type) where
  use₁ : P (γ size) → P (full′ size)
  use₁ = subst P (γ-compute size)

  use₂ : P (γ size) → P (full′ size)
  use₂ = subst P (γ-compute size)

  use₃ : P (γ size) → P (full′ size)
  use₃ = subst P (γ-compute size)
