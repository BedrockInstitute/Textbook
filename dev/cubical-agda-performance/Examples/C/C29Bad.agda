{-# OPTIONS --safe --cubical --guardedness #-}
-- C-29, bad: the stage A is bound as a slot of the environment that the
-- evaluator reads. Every statement about the stage evaluates the built tree to
-- reach the slot.
module Examples.C.C29Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Unit
open import Examples.Common.Formula

slot : Type → ℕ → Type
slot A zero    = A
slot A (suc k) = Unit

size : ℕ
size = 16

module _ (A : Type) where
  at₁ : ⟦ conj size ⟧ (slot A) → Spec size (λ _ → A)
  at₁ x = x

  at₂ : Spec size (λ _ → A) → ⟦ conj size ⟧ (slot A)
  at₂ x = x
