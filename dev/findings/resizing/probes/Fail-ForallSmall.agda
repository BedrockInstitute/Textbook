{-# OPTIONS --cubical --safe --guardedness #-}
-- EXPECT: fail
-- Probe (expected failure; 2026-10-08, ported to the current names 2026-10-12).
-- Membership and equality of V♯ are valued in the small truth values Ω♯ ℓ
-- (V.Hierarchy.locallySmall, ∈-small), but the unbounded universal quantifier over
-- V♯ : Type (ℓ+1) cannot be Ω♯ ℓ-valued: a Π over V♯ lives at ℓ+1. Truth values of
-- unbounded formulas are therefore forced to Ω♯⁺ ℓ, one level above the topology.
-- Expected message:
--   [UnequalSorts] Type (ℓ-suc ℓ) != Type ℓ when checking that the expression
--   (x : V♯) → ⟨ F x .fst ⟩ has type Type (ℓ-max ℓ ℓ)
--   (wave L1, 2026-10-15: the quantifier is written as the Π type it was)
open import Base.Prelude
module Fail-ForallSmall {ℓ : Level} where
open import Base.DoubleNegationSheaf using ( Ω♯; nullΠ )
open import V.Hierarchy {ℓ} using ( V♯ )

∀₀ : (V♯ → Ω♯ ℓ) → Ω♯ ℓ
∀₀ F = (((x : V♯) → ⟨ F x .fst ⟩) , isPropΠ λ x → ⟨ F x .fst ⟩isProp) , nullΠ ℓ (λ x → F x .fst) (λ x → F x .snd)
