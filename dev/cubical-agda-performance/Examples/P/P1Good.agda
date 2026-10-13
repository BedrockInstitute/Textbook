{-# OPTIONS --safe --cubical --guardedness #-}
-- P-1, good: the same path written as a path lambda. Nothing is inferred; the
-- boundary check compares the endpoints `g (h (e i0))` and `g (h a)` by eta at
-- every level of the nested product, a smaller cost that still grows with the
-- tree (P-2).
module Examples.P.P1Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 14

module _ (g h : Fam (full size) → Fam (full size)) (a b : Fam (full size)) (e : a ≡ b) where
  q : g (h a) ≡ g (h b)
  q = λ i → g (h (e i))
