{-# OPTIONS --safe --cubical --guardedness #-}
-- C-1, good: the spelling identity is proved once at the syntax level, by
-- induction at a variable formula, where it is free; the lemma transports along
-- it and no conversion compares the two evaluations.
module Examples.C.C1Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Formula

bounded : Form → Form
bounded (atom k) = atom k
bounded (φ ∧f ψ) = bounded φ ∧f bounded ψ

bounded≡ : (φ : Form) → bounded φ ≡ φ
bounded≡ (atom k) = refl
bounded≡ (φ ∧f ψ) = cong₂ _∧f_ (bounded≡ φ) (bounded≡ ψ)

size : ℕ
size = 17

module _ (ρ : ℕ → Type) where
  lemma : ⟦ bounded (conj size) ⟧ ρ → ⟦ conj size ⟧ ρ
  lemma = subst (λ ψ → ⟦ ψ ⟧ ρ) (bounded≡ (conj size))
