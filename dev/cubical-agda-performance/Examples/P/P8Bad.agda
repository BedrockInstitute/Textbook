{-# OPTIONS --safe --cubical --guardedness #-}
-- P-8, bad: a dependent path over a family that names the computed path
-- `full≡full′ size`. Checking the filler against the stated endpoint compares
-- `subst Fam p x` with `transport (λ i → Fam (p i)) x` at the concrete path,
-- where both transports compute, level by level, through the family.
module Examples.P.P8Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

module _ (x : Fam (full size)) where
  moved : PathP (λ i → Fam (full≡full′ size i)) x
                (subst {x = full size} {y = full′ size} Fam (full≡full′ size) x)
  moved = transport-filler (λ i → Fam (full≡full′ size i)) x
