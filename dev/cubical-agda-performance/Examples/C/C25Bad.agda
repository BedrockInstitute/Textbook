{-# OPTIONS --safe --cubical --guardedness #-}
-- C-25, bad: an eraser recurses on a proof argument. Two proofs of the same
-- count are compared through `refl`, which unfolds the eraser over the whole
-- tree with both proofs.
module Examples.C.C25Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Examples.Common.Tree

count : Tree → ℕ
count leaf       = 0
count (node l r) = count l + count r

erase : (t : Tree) → count t ≡ 0 → Tree
erase leaf       p = leaf
erase (node l r) p = node (erase l (fst (m+n≡0→m≡0×n≡0 p))) (erase r (snd (m+n≡0→m≡0×n≡0 p)))

size : ℕ
size = 16

module _ (p q : count (full size) ≡ 0) where
  same : erase (full size) p ≡ erase (full size) q
  same = refl
