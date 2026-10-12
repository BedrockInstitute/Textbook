{-# OPTIONS --safe --cubical --guardedness #-}
-- P-3, good: the same path as an interval lambda over the components. Nothing
-- is inferred. The boundary check compares `(p i0 , q i0)` with `x` by eta at
-- every level of the nested product, a smaller cost that still grows with the
-- tree (P-1, P-2).
module Examples.P.P3Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Examples.Common.Tree

size : ℕ
size = 14

module _ (x y : Fam (full size)) (p : fst x ≡ fst y) (q : snd x ≡ snd y) where
  path : x ≡ y
  path = λ i → (p i , q i)
