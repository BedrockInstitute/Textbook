{-# OPTIONS --safe --cubical --guardedness #-}
-- C-22, good: the coding is an inductive relation; the fact that the built
-- formula has a code is an instance of a lemma at a variable formula, and no
-- code value is compared.
module Examples.C.C22Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree
open import Examples.Common.Formula

data Codes : Form → Tree → Type where
  c-atom : (k : ℕ) → Codes (atom k) leaf
  c-and  : {φ ψ : Form} {s t : Tree} → Codes φ s → Codes ψ t → Codes (φ ∧f ψ) (node s t)

code : Form → Tree
code (atom k) = leaf
code (φ ∧f ψ) = node (code φ) (code ψ)

codes : (φ : Form) → Codes φ (code φ)
codes (atom k) = c-atom k
codes (φ ∧f ψ) = c-and (codes φ) (codes ψ)

size : ℕ
size = 18

coded : Codes (conj size) (code (conj size))
coded = codes (conj size)
