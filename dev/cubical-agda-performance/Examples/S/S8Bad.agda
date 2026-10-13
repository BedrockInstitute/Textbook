{-# OPTIONS --safe --cubical --guardedness #-}
-- S-8, bad: four consumers each invoke the same expensive conversion. Sealing
-- each consumer's own alias would not help: every alias still pays once.
module Examples.S.S8Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

module Consumers (P : Tree → Type) where
  opaque
    use₁ : P (full size) → P (full′ size)
    use₁ x = x

  opaque
    use₂ : P (full size) → P (full′ size)
    use₂ x = x

  opaque
    use₃ : P (full size) → P (full′ size)
    use₃ x = x

  opaque
    use₄ : P (full size) → P (full′ size)
    use₄ x = x
