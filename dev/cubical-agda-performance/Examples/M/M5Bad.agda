{-# OPTIONS --safe --cubical --guardedness #-}
-- M-5, bad: derived data of a module are defined outside it, through a named
-- alias of the concrete instance. Its fact is then stated at the concrete
-- slot, where `refl` is accepted only after the alias is unfolded and the
-- whole tree normalized.
module Examples.M.M5Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

module Order (t : Tree) where
  base : Tree
  base = node t t

module O = Order (full size)

fringe : Tree
fringe = mirror O.base

fringe-spec : mirror fringe ≡ O.base
fringe-spec = refl
