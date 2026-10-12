{-# OPTIONS --safe --cubical --guardedness #-}
-- M-10, two spellings: the applications take the same tree in two spellings.
-- The seals are stuck, so `refl` compares their arguments, and the shared form
-- pays a conversion of the two trees.
module Examples.M.M10Spelled where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 16

module Walk (t : Tree) where
  opaque
    seal : Tree
    seal = mirror t

module A = Walk (full size)
module B = Walk (full′ size)

shared : A.seal ≡ B.seal
shared = refl
