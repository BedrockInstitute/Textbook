{-# OPTIONS --safe --cubical --guardedness #-}
-- A-3, good: the index is passed explicitly and the argument is stated at the
-- spelling the lemma expects, so the unifier compares the arguments of a
-- shared head and never inverts `mirror`. (Passing the index explicitly while
-- keeping the argument at `Q (full size)` costs as much as A3Bad: the
-- conversion `mirror (mirror (full size)) = full size` is the same work.)
module Examples.A.A3Good where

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

x : Q (mirror (mirror (full size)))
x = q _

use : R (mirror (full size))
use = lemma {t = mirror (full size)} x
