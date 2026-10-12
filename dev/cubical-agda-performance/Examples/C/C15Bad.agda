{-# OPTIONS --safe --cubical --guardedness #-}
-- C-15, bad: three consumers read the evaluator at a built tree against the
-- hand-written specification. The carrier ρ is a module parameter, a variable,
-- and still every reading unfolds the whole tree.
module Examples.C.C15Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Formula

size : ℕ
size = 16

module _ (ρ : ℕ → Type) where
  use₁ : ⟦ conj size ⟧ ρ → Spec size ρ
  use₁ x = x

  use₂ : ⟦ conj size ⟧ ρ → Spec size ρ
  use₂ x = x

  use₃ : ⟦ conj size ⟧ ρ → Spec size ρ
  use₃ x = x
