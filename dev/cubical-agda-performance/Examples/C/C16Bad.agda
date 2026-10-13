{-# OPTIONS --safe --cubical --guardedness #-}
-- C-16, bad: a structurally recursive renaming lemma is applied to the built
-- tree inside three proofs. Each application delivers its conclusion at the
-- built tree, and the proof's statement reads it in the consumer's spelling,
-- so the tree is unfolded once per proof.
module Examples.C.C16Bad where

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

module _ (ρ : ℕ → Type) where
  use₁ : ⟦ ren suc (conj size) ⟧ ρ → Spec size (λ k → ρ (suc k))
  use₁ = ren-sound suc (conj size) ρ

  use₂ : ⟦ ren suc (conj size) ⟧ ρ → Spec size (λ k → ρ (suc k))
  use₂ = ren-sound suc (conj size) ρ

  use₃ : ⟦ ren suc (conj size) ⟧ ρ → Spec size (λ k → ρ (suc k))
  use₃ = ren-sound suc (conj size) ρ
