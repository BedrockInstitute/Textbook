{-# OPTIONS --safe --cubical --guardedness #-}
-- M-19, parameter: a classical principle (decidability of every proposition,
-- that is excluded middle) is a module parameter, not a postulate, so the
-- module stays `--safe`. The parameter is a variable and never unfolds; the
-- content below uses it once and is otherwise the content of M19Plain.
module Examples.M.M19Param where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Relation.Nullary
open import Examples.Common.Tree

size : ℕ
size = 16

module Classical (lem : (P : Type) → isProp P → Dec P) where
  pick : (P : Type) → isProp P → Tree
  pick P isP with lem P isP
  ... | yes _ = full size
  ... | no _  = full′ size

  rows : (t : Tree) → mirror (node t t) ≡ node (mirror t) (mirror t)
  rows t = refl

  spine : full size ≡ full′ size
  spine = full≡full′ size

  same : full′ size ≡ full size
  same = sym spine
