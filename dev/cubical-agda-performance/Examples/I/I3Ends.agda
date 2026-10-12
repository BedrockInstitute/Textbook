{-# OPTIONS --safe --cubical --guardedness #-}
-- I-3, ends: only the endpoints are passed explicitly; the type family is
-- still left to the unifier.
module Examples.I.I3Ends where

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
  path = ΣPathP {x = x} {y = y} (p , q)
