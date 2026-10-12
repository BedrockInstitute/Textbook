{-# OPTIONS --safe --cubical --guardedness #-}
-- I-3, family: only the type family is passed explicitly; the endpoints are
-- still left to the unifier.
module Examples.I.I3Family where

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
  path = ΣPathP {A = λ _ → Fam (full (predℕ size))} {B = λ _ _ → Fam (full (predℕ size))} (p , q)
