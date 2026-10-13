{-# OPTIONS --safe --cubical --guardedness #-}
-- S-3, bad: a built syntax tree left transparent. Each consumer reads the
-- evaluated formula at a concrete environment, in the consumer's own
-- statement of what it says, and every reading normalizes the whole tree.
module Examples.S.S3Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit
open import Examples.Common.Formula

size : ℕ
size = 14

φ₀ : Form
φ₀ = conj size

ρ₀ : ℕ → Type
ρ₀ _ = Unit

out₁ : ⟦ φ₀ ⟧ ρ₀ → Spec size ρ₀
out₁ x = x

out₂ : ⟦ φ₀ ⟧ ρ₀ → Spec size ρ₀
out₂ x = x

out₃ : ⟦ φ₀ ⟧ ρ₀ → Spec size ρ₀
out₃ x = x

in₁ : Spec size ρ₀ → ⟦ φ₀ ⟧ ρ₀
in₁ x = x

in₂ : Spec size ρ₀ → ⟦ φ₀ ⟧ ρ₀
in₂ x = x

in₃ : Spec size ρ₀ → ⟦ φ₀ ⟧ ρ₀
in₃ x = x
