{-# OPTIONS --safe --cubical --guardedness #-}
-- C-16, good: the proofs take the lemma's conclusion, in their own spelling, as
-- a module hypothesis. The lemma meets the built tree once, where the module is
-- instantiated, and the proofs never unfold it.
module Examples.C.C16Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma
open import Examples.Common.Formula

ren : (ℕ → ℕ) → Form → Form
ren f (atom k) = atom (f k)
ren f (φ ∧f ψ) = ren f φ ∧f ren f ψ

ren-sound : (f : ℕ → ℕ) (φ : Form) (ρ : ℕ → Type) → ⟦ ren f φ ⟧ ρ → ⟦ φ ⟧ (λ k → ρ (f k))
ren-sound f (atom k) ρ x       = x
ren-sound f (φ ∧f ψ) ρ (a , b) = ren-sound f φ ρ a , ren-sound f ψ ρ b

size : ℕ
size = 16

module Uses (ρ : ℕ → Type) (transfer : ⟦ ren suc (conj size) ⟧ ρ → Spec size (λ k → ρ (suc k))) where
  use₁ : ⟦ ren suc (conj size) ⟧ ρ → Spec size (λ k → ρ (suc k))
  use₁ = transfer

  use₂ : ⟦ ren suc (conj size) ⟧ ρ → Spec size (λ k → ρ (suc k))
  use₂ = transfer

  use₃ : ⟦ ren suc (conj size) ⟧ ρ → Spec size (λ k → ρ (suc k))
  use₃ = transfer

module _ (ρ : ℕ → Type) where
  open Uses ρ (ren-sound suc (conj size) ρ)
