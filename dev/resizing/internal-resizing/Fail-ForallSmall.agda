{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe C4 (expected failure).  Membership and equality of V♯ are Ω₀-valued
-- (LocallySmall), but the unbounded universal quantifier over V♯ : Type (ℓ+1)
-- cannot be Ω₀-valued: a Π over V♯ lives at ℓ+1.  Truth values of unbounded
-- formulas are therefore forced to Ω♯ ℓ, one level above the topology.
open import Base.Prelude
module Fail-ForallSmall {ℓ : Level} where
open import Base.DoubleNegationSheaf using ( nullΠ )
open import V.Hierarchy {ℓ} using ( V♯ )
open import LocallySmall {ℓ} using ( Ω₀ )

∀₀ : (V♯ → Ω₀) → Ω₀
∀₀ F = (∀[ x ∶ V♯ ] F x .fst) , nullΠ ℓ (λ x → F x .fst) (λ x → F x .snd)
