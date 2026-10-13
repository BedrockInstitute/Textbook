{-# OPTIONS --safe --cubical --guardedness #-}
-- C-5, good: the proof is named once and the name is used in the type and in
-- the body, so it is elaborated once and the two sides are syntactically equal.
module Examples.C.C5Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Examples.Common.Tree

count : Tree → ℕ
count leaf       = 0
count (node l r) = count l + count r

size : ℕ
size = 17

p : count (full size) ≡ 0
p = refl

module _ (g : (t : Tree) → count t ≡ 0 → Tree) (P : Tree → Type)
         (h : (t : Tree) (p : count t ≡ 0) → P (g t p)) where
  t₀ : P (g (full size) p)
  t₀ = h (full size) p
