{-# OPTIONS --safe --cubical --guardedness #-}
-- C-25, good: an irrelevance lemma, proved once by induction at a variable
-- tree, relates the two erasures; no proofs are compared.
module Examples.C.C25Good where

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

erase-cong : (t : Tree) (p q : count t ≡ 0) → erase t p ≡ erase t q
erase-cong leaf       p q = refl
erase-cong (node l r) p q =
  cong₂ node (erase-cong l (fst (m+n≡0→m≡0×n≡0 p)) (fst (m+n≡0→m≡0×n≡0 q)))
             (erase-cong r (snd (m+n≡0→m≡0×n≡0 p)) (snd (m+n≡0→m≡0×n≡0 q)))

size : ℕ
size = 16

module _ (p q : count (full size) ≡ 0) where
  same : erase (full size) p ≡ erase (full size) q
  same = erase-cong (full size) p q
