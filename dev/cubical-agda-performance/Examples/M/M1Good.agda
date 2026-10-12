{-# OPTIONS --safe --cubical --guardedness #-}
-- M-1, good: the rows are proved once, in a module whose parameter is a
-- variable tree, from a lemma proved by induction. Nothing can unfold at the
-- parameter. The module is instantiated once at the concrete tree, and the
-- concrete statements read the instance.
module Examples.M.M1Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 16

mirror-invol : (t : Tree) → mirror (mirror t) ≡ t
mirror-invol leaf       = refl
mirror-invol (node l r) = cong₂ node (mirror-invol l) (mirror-invol r)

module Rows (t : Tree) where
  row₁ : mirror (mirror t) ≡ t
  row₁ = mirror-invol t

  row₂ : mirror (mirror (node t leaf)) ≡ node t leaf
  row₂ = mirror-invol (node t leaf)

  row₃ : mirror (mirror (node leaf t)) ≡ node leaf t
  row₃ = mirror-invol (node leaf t)

  row₄ : mirror (mirror (node t t)) ≡ node t t
  row₄ = mirror-invol (node t t)

module Here = Rows (full size)

row₁ : mirror (mirror (full size)) ≡ full size
row₁ = Here.row₁

row₂ : mirror (mirror (node (full size) leaf)) ≡ node (full size) leaf
row₂ = Here.row₂

row₃ : mirror (mirror (node leaf (full size))) ≡ node leaf (full size)
row₃ = Here.row₃

row₄ : mirror (mirror (node (full size) (full size))) ≡ node (full size) (full size)
row₄ = Here.row₄
