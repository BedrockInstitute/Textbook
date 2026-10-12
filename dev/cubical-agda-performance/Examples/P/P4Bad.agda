{-# OPTIONS --safe --cubical --guardedness #-}
-- P-4, bad: two propositions built from concrete data, `Fam (full size)` and
-- `Fam (full′ size)`, related by a path built with `hPropExt` from their two
-- directions. A consumer that receives the path must transport along it.
module Examples.P.P4Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence using (hPropExt)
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

same : Fam (full size) ≡ Fam (full′ size)
same = hPropExt {A = Fam (full size)} {B = Fam (full′ size)} (isPropFam (full size)) (isPropFam (full′ size)) there back

module _ (x : Fam (full size)) where
  y : Fam (full′ size)
  y = transport same x
