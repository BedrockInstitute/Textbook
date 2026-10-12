{-# OPTIONS --safe --cubical --guardedness #-}
-- C-17, good: the certificate is computed on the unplaced tree and composed
-- with a lemma, proved at a variable formula, that placement preserves it.
module Examples.C.C17Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Bool
open import Examples.Common.Formula

place : Form → Form
place (atom k) = atom (suc k)
place (φ ∧f ψ) = place φ ∧f place ψ

check : Form → Bool
check (atom k) = true
check (φ ∧f ψ) = check φ and check ψ

check-place : (φ : Form) → check (place φ) ≡ check φ
check-place (atom k) = refl
check-place (φ ∧f ψ) = cong₂ _and_ (check-place φ) (check-place ψ)

size : ℕ
size = 18

certified₀ : check (conj size) ≡ true
certified₀ = refl

certified : check (place (conj size)) ≡ true
certified = check-place (conj size) ∙ certified₀
