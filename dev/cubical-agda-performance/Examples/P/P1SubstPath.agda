{-# OPTIONS --safe --cubical --guardedness #-}
-- P-1, one path and one subst: the remedy of the rule's Do, a non-dependent
-- motive `P` and a path lambda, with the implicit arguments still inferred. It
-- costs what the dependent form costs: the inference, not the motive, is paid.
module Examples.P.P1SubstPath where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 14

module _ (P : Fam (full size) → Type) (h : Fam (full size) → Fam (full size))
         (a b : Fam (full size)) (e : a ≡ b) (x : P (h a)) where
  q : P (h b)
  q = subst P (λ i → h (e i)) x
