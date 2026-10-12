{-# OPTIONS --safe --cubical --guardedness #-}
-- P-9, bad: a statement names a transported term, and the hypothesis that
-- proves it names the same transport in its other spelling. Checking the body
-- compares `subst Fam p x` with `transport (λ i → Fam (p i)) x` at the
-- concrete path, where both transports compute through the family.
module Examples.P.P9Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

module _ (Q : Fam (full′ size) → Type) (x : Fam (full size))
         (h : Q (transport (λ i → Fam (full≡full′ size i)) x)) where
  stmt : Q (subst {x = full size} {y = full′ size} Fam (full≡full′ size) x)
  stmt = h
