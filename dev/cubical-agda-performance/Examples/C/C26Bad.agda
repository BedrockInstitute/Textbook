{-# OPTIONS --safe --cubical --guardedness #-}
-- C-26, bad: the vector is obtained through the library's round-trip
-- equivalence between FinVec and Vec, and a `refl` about the result unfolds
-- the equivalence machinery at concrete data.
module Examples.C.C26Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.FinData using (FinVec)
open import Cubical.Data.Vec
open import Examples.Common.Tree

size : ℕ
size = 14

toVec : FinVec Tree 8 → Vec Tree 8
toVec = equivFun (FinVec≃Vec 8)

check : toVec (λ _ → full size) ≡ replicate (full size)
check = refl
