{-# OPTIONS --safe --cubical --guardedness #-}
-- P-4, good: the same equivalence of propositions carried as its two
-- directions. A consumer applies the direction it needs.
module Examples.P.P4Good where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Examples.Common.Tree

size : ℕ
size = 16

isPropFam : (t : Tree) → isProp (Fam t)
isPropFam leaf       = isPropUnit
isPropFam (node l r) = isProp× (isPropFam l) (isPropFam r)

there : Fam (full size) → Fam (full′ size)
there = subst {x = full size} {y = full′ size} Fam (full≡full′ size)

back : Fam (full′ size) → Fam (full size)
back = subst {x = full′ size} {y = full size} Fam (sym (full≡full′ size))

module _ (x : Fam (full size)) where
  y : Fam (full′ size)
  y = there x
