{-# OPTIONS --safe --cubical --guardedness #-}
-- P-1, dependent subst: `subst` with the dependent motive `λ p → P (h p)`
-- and its implicit arguments left to inference, at the heavy type.
module Examples.P.P1Subst where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 14

module _ (P : Fam (full size) → Type) (h : Fam (full size) → Fam (full size))
         (a b : Fam (full size)) (e : a ≡ b) (x : P (h a)) where
  q : P (h b)
  q = subst (λ p → P (h p)) e x
