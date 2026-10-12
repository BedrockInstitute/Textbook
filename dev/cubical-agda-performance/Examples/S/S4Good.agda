{-# OPTIONS --safe --cubical --guardedness #-}
-- S-4, good: the conclusion type is named and sealed before the frame is
-- instantiated, and one reading lemma, proved at a variable, turns it into the
-- consumer's statement. The instance never unfolds.
module Examples.S.S4Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Examples.Common.Tree

Fam : Tree → Type
Fam leaf       = Unit
Fam (node l r) = Fam l × Fam r

famAll : (t : Tree) → Fam t
famAll leaf       = tt
famAll (node l r) = famAll l , famAll r

mirror² : (t : Tree) → mirror (mirror t) ≡ t
mirror² leaf       = refl
mirror² (node l r) = cong₂ node (mirror² l) (mirror² r)

opaque
  Holds : Tree → Type
  Holds a = Fam (mirror (mirror a))

  thm : (a : Tree) → Holds a
  thm a = famAll (mirror (mirror a))

  read : (a : Tree) → Holds a → Fam a
  read a = subst Fam (mirror² a)

size : ℕ
size = 18

use : Fam (full size)
use = read (full size) (thm (full size))
