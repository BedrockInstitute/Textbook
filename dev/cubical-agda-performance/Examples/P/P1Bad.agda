{-# OPTIONS --safe --cubical --guardedness #-}
-- P-1, bad: `cong` over a composite at a concrete heavy type, with its
-- implicit arguments (the types, the family and the endpoints) left to
-- inference. Solving them at `Fam (full size)`, a nested product with one
-- factor per leaf, costs more than everything else in the module.
module Examples.P.P1Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 14

module _ (g h : Fam (full size) → Fam (full size)) (a b : Fam (full size)) (e : a ≡ b) where
  q : g (h a) ≡ g (h b)
  q = cong (λ p → g (h p)) e
