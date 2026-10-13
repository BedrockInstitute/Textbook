{-# OPTIONS --safe --cubical --guardedness #-}
-- P-1, dependent subst with implicits: the dependent motive of `P1Subst`
-- with the type and the endpoints given.
module Examples.P.P1SubstImplicit where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 14

module _ (P : Fam (full size) → Type) (h : Fam (full size) → Fam (full size))
         (a b : Fam (full size)) (e : a ≡ b) (x : P (h a)) where
  q : P (h b)
  q = subst {A = Fam (full size)} {x = a} {y = b} (λ p → P (h p)) e x
