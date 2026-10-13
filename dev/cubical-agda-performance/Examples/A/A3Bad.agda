{-# OPTIONS --safe --cubical --guardedness #-}
-- A-3, bad: the implicit index of `lemma` must be solved from an argument
-- whose type does not show the lemma's head. The unifier inverts the
-- constructor-headed function `mirror` against `full size`, which normalizes
-- the whole tree, one node at a time.
module Examples.A.A3Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

data Q : Tree → Type where
  q : (t : Tree) → Q t

data R : Tree → Type where
  r : (t : Tree) → R t

lemma : {t : Tree} → Q (mirror t) → R t
lemma {t} _ = r t

size : ℕ
size = 18

x : Q (full size)
x = q _

use : R (mirror (full size))
use = lemma x
