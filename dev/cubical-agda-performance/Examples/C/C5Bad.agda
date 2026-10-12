{-# OPTIONS --safe --cubical --guardedness #-}
-- C-5, bad: the proof `refl : count t ≡ 0` is written inline twice, once in
-- the type and once in the body. Each occurrence is elaborated separately, and
-- each elaboration normalizes `count` over the whole tree.
module Examples.C.C5Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Examples.Common.Tree

count : Tree → ℕ
count leaf       = 0
count (node l r) = count l + count r

size : ℕ
size = 17

module _ (g : (t : Tree) → count t ≡ 0 → Tree) (P : Tree → Type)
         (h : (t : Tree) (p : count t ≡ 0) → P (g t p)) where
  t₀ : P (g (full size) refl)
  t₀ = h (full size) refl
