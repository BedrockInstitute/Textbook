{-# OPTIONS --safe --cubical --guardedness #-}
-- S-16, bad: a seal that no longer pays. Its consumers already state their
-- facts at the sealed definition's own spelling, so there is no conversion to
-- prevent; the seal costs a read lemma and a transport per consumer.
module Examples.S.S16Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

opaque
  big : Tree
  big = full size

  big-def : big ≡ full size
  big-def = refl

module Consumers (P : Tree → Type) where
  use₁ : P big → P (full size)
  use₁ = subst P big-def

  use₂ : P big → P (full size)
  use₂ = subst P big-def

  use₃ : P big → P (full size)
  use₃ = subst P big-def
