{-# OPTIONS --safe --cubical --guardedness #-}
-- M-5, good: the derived data and its fact are defined in the module whose
-- telescope binds the tree. At the parameter nothing unfolds; the fact is
-- proved once from a lemma, and the instance only reads it.
module Examples.M.M5Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

mirror-invol : (t : Tree) → mirror (mirror t) ≡ t
mirror-invol leaf       = refl
mirror-invol (node l r) = cong₂ node (mirror-invol l) (mirror-invol r)

module Order (t : Tree) where
  base : Tree
  base = node t t

  fringe : Tree
  fringe = mirror base

  fringe-spec : mirror fringe ≡ base
  fringe-spec = mirror-invol base

module O = Order (full size)

fringe-spec : mirror O.fringe ≡ O.base
fringe-spec = O.fringe-spec
