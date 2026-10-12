{-# OPTIONS --safe --cubical --guardedness #-}
-- E-4, let: the same pair destructured by a `let` pattern. Agda 2.8.0
-- translates a `let` pattern on a record type into projections, so this form
-- costs what E4Good costs; the definitional-equality trouble the rule reports
-- for `let` patterns appeared in other proofs and is not shown here.
module Examples.E.E4Let where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Examples.Common.Tree

Fam : Tree → Type
Fam leaf       = Unit
Fam (node l r) = Fam l × Fam r

size : ℕ
size = 16

module _ (g : (t : Tree) → Fam t × Fam t) where
  first : Fam (full size)
  first = let (a , b) = g (full size) in a
