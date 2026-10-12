{-# OPTIONS --safe --cubical --guardedness #-}
-- S-7, bad: a sealed tree that exports only the `out` direction. Consumers
-- that must assemble the evaluated formula open the seal themselves, each in
-- its own `unfolding` block, and each pays one normalization of the tree at
-- the concrete environment.
module Examples.S.S7Bad where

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

ρ₀ : ℕ → Type
ρ₀ _ = Unit

opaque
  unfolding φ₀

  in₁ : Spec size ρ₀ → ⟦ φ₀ ⟧ ρ₀
  in₁ x = x

opaque
  unfolding φ₀

  in₂ : Spec size ρ₀ → ⟦ φ₀ ⟧ ρ₀
  in₂ x = x

opaque
  unfolding φ₀

  in₃ : Spec size ρ₀ → ⟦ φ₀ ⟧ ρ₀
  in₃ x = x
