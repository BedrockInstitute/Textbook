{-# OPTIONS --safe --cubical --guardedness #-}
-- M-19, control: the content of M19Param without the classical parameter and
-- without the one definition that uses it.
module Examples.M.M19Plain where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Relation.Nullary
open import Examples.Common.Tree

size : ℕ
size = 16

module Constructive where
  rows : (t : Tree) → mirror (node t t) ≡ node (mirror t) (mirror t)
  rows t = refl

  spine : full size ≡ full′ size
  spine = full≡full′ size

  same : full′ size ≡ full size
  same = sym spine
