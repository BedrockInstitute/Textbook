{-# OPTIONS --safe --cubical --guardedness #-}
-- I-3, bad: `ΣPathP` with all its implicit arguments left to inference, at a
-- pair type whose components are a computing family at a concrete tree. The
-- unifier solves the type family and the endpoints against `Fam (full size)`,
-- a nested product with one factor per leaf.
module Examples.I.I3Bad where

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
  path = ΣPathP (p , q)
