{-# OPTIONS --safe --cubical --guardedness #-}
-- P-10, alias: the reading is an alias `back = x`, with no transport. The
-- consumer's type `Q back` is compared with `Q x` at the record type
-- `Fam (full size)`, and Agda compares the two by eta, one projection at a
-- time, down to every leaf, before it unfolds the alias. This costs what the
-- round trip of the bad module costs.
module Examples.P.P10Alias where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

module _ (Q : Fam (full size) → Type) (x : Fam (full size)) (q : Q x) where
  back : Fam (full size)
  back = x

  use : Q back
  use = q
