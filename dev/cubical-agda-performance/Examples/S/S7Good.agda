{-# OPTIONS --safe --cubical --guardedness #-}
-- S-7, good: the seal exports both directions, proved in one place at a
-- variable environment. Assembling consumers apply `in′` and never unfold.
module Examples.S.S7Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit
open import Examples.Common.Formula

size : ℕ
size = 14

opaque
  φ₀ : Form
  φ₀ = conj size

  out : (ρ : ℕ → Type) → ⟦ φ₀ ⟧ ρ → Spec size ρ
  out ρ x = x

  in′ : (ρ : ℕ → Type) → Spec size ρ → ⟦ φ₀ ⟧ ρ
  in′ ρ x = x

ρ₀ : ℕ → Type
ρ₀ _ = Unit

in₁ : Spec size ρ₀ → ⟦ φ₀ ⟧ ρ₀
in₁ = in′ ρ₀

in₂ : Spec size ρ₀ → ⟦ φ₀ ⟧ ρ₀
in₂ = in′ ρ₀

in₃ : Spec size ρ₀ → ⟦ φ₀ ⟧ ρ₀
in₃ = in′ ρ₀
