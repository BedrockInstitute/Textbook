{-# OPTIONS --cubical --safe --guardedness #-}
-- EXPECT: fail
-- Probe (expected failure; 2026-10-08, ported to the current names 2026-10-12).
-- A sheaf hierarchy at Type (ℓ+1) cannot glue along irrefutable propositions at
-- level ℓ+1: the constructor is too large for the sort of the data type. This is
-- why the topology of V♯ is one level below its carrier, and why its truth values
-- (at the carrier's level, see Fail-ForallSmall) are one level above the topology.
-- Expected message:
--   [ConstructorDoesNotFitInData] Constructor glue of inferred sort
--   Type (ℓ-suc (ℓ-suc ℓ)) does not fit into data type of sort Type (ℓ-suc ℓ)
open import Base.Prelude
module Fail-GlueBig {ℓ : Level} where
open import Base.DoubleNegationSheaf using ( isIrrefutable )

data V' : Type (ℓ-suc ℓ) where
  sett : (X : Type ℓ) → (X → V') → V'
  glue : (P : hProp (ℓ-suc ℓ)) → isIrrefutable ⟨ P ⟩ → (⟨ P ⟩ → V') → V'
