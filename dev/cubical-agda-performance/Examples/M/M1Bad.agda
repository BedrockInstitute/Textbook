{-# OPTIONS --safe --cubical --guardedness #-}
-- M-1, bad: four rows stated and proved at the concrete tree. Each `refl`
-- normalizes the double mirror of a tree with 2^size leaves and compares it
-- with the tree, node by node.
module Examples.M.M1Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 16

row₁ : mirror (mirror (full size)) ≡ full size
row₁ = refl

row₂ : mirror (mirror (node (full size) leaf)) ≡ node (full size) leaf
row₂ = refl

row₃ : mirror (mirror (node leaf (full size))) ≡ node leaf (full size)
row₃ = refl

row₄ : mirror (mirror (node (full size) (full size))) ≡ node (full size) (full size)
row₄ = refl
