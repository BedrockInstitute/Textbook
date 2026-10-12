{-# OPTIONS --safe --cubical --guardedness #-}
-- S-3, good: the tree is sealed, and two reading lemmas (out and in) are
-- proved once inside the seal at a variable environment. Each costs one
-- normalization of the tree; the consumers apply them and pay nothing.
module Examples.S.S3Good where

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

out₁ : ⟦ φ₀ ⟧ ρ₀ → Spec size ρ₀
out₁ = out ρ₀

out₂ : ⟦ φ₀ ⟧ ρ₀ → Spec size ρ₀
out₂ = out ρ₀

out₃ : ⟦ φ₀ ⟧ ρ₀ → Spec size ρ₀
out₃ = out ρ₀

in₁ : Spec size ρ₀ → ⟦ φ₀ ⟧ ρ₀
in₁ = in′ ρ₀

in₂ : Spec size ρ₀ → ⟦ φ₀ ⟧ ρ₀
in₂ = in′ ρ₀

in₃ : Spec size ρ₀ → ⟦ φ₀ ⟧ ρ₀
in₃ = in′ ρ₀
