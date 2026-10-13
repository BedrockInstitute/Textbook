{-# OPTIONS --safe --cubical --guardedness #-}
-- C-22, bad: a code value appears in an equation that the checker must decide.
-- `code` encodes a formula as a nested tree; comparing the code of the built
-- formula with the expected code by `refl` normalizes both.
module Examples.C.C22Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree
open import Examples.Common.Formula

code : Form → Tree
code (atom k) = leaf
code (φ ∧f ψ) = node (code φ) (code ψ)

size : ℕ
size = 18

coded : code (conj size) ≡ full′ size
coded = refl
