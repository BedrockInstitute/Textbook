{-# OPTIONS --safe --cubical --guardedness #-}
-- P-10, good: the consumer reads `x` itself, with no transport and no alias;
-- its type matches syntactically.
module Examples.P.P10Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

module _ (Q : Fam (full size) → Type) (x : Fam (full size)) (q : Q x) where
  use : Q x
  use = q
