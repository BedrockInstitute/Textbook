{-# OPTIONS --safe --cubical --guardedness #-}
-- S-6, bad: the read lemma of a seal stops one layer short of the form its
-- consumers rewrite with. Each consumer transports along it and then makes
-- the checker convert `full size` to `full′ size`.
module Examples.S.S6Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

opaque
  γ : ℕ → Tree
  γ = full

  γ-compute : (n : ℕ) → γ n ≡ full n
  γ-compute n = refl

size : ℕ
size = 18

module Consumers (P : Tree → Type) where
  use₁ : P (γ size) → P (full′ size)
  use₁ = subst P (γ-compute size)

  use₂ : P (γ size) → P (full′ size)
  use₂ = subst P (γ-compute size)

  use₃ : P (γ size) → P (full′ size)
  use₃ = subst P (γ-compute size)
