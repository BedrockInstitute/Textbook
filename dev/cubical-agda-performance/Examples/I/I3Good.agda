{-# OPTIONS --safe --cubical --guardedness #-}
-- I-3, good: the type family and the endpoints are passed explicitly, the way
-- the library's own call sites do. Nothing is left for the unifier to solve.
module Examples.I.I3Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; predℕ)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Examples.Common.Tree

Fam : Tree → Type
Fam leaf       = Unit
Fam (node l r) = Fam l × Fam r

size : ℕ
size = 14

module _ (x y : Fam (full size)) (p : fst x ≡ fst y) (q : snd x ≡ snd y) where
  path : x ≡ y
  path = ΣPathP {A = λ _ → Fam (full (predℕ size))} {B = λ _ _ → Fam (full (predℕ size))}
                {x = x} {y = y} (p , q)
