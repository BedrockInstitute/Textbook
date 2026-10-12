{-# OPTIONS --safe --cubical --guardedness #-}
-- M-10, same arguments: the copies of a sealed definition made by two
-- applications at syntactically equal arguments are the same term, so the
-- shared form holds by `refl` at no cost.
module Examples.M.M10Same where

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
module B = Walk (full size)

shared : A.seal ≡ B.seal
shared = refl
