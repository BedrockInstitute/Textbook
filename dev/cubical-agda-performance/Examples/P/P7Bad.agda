{-# OPTIONS --safe --cubical --guardedness #-}
-- P-7, bad: a value of the heavy type `Fam (full size)` is moved by a
-- transport along a path of types, `cong Fam (full≡full′ size)`, whose motive
-- is the heavy type itself.
module Examples.P.P7Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

module _ (prod : (t : Tree) → Fam t) (x : Fam (full size)) where
  moved : Fam (full′ size)
  moved = transport (cong {x = full size} {y = full′ size} Fam (full≡full′ size)) x
