{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe C3 (expected failure).  A sheaf hierarchy at Type (ℓ+1) cannot glue
-- along dense propositions at level ℓ+1: the constructor is too large for the
-- sort of the data type.  This is why V♯'s topology is one level below its
-- carrier, and why its truth values (at the carrier's level, see
-- Fail-ForallSmall) are one level above the topology.
open import Base.Prelude
module Fail-GlueBig {ℓ : Level} where
open import Base.DoubleNegationSheaf using ( isDense )

data V' : Type (ℓ-suc ℓ) where
  sett : (X : Type ℓ) → (X → V') → V'
  glue : (P : hProp (ℓ-suc ℓ)) → isDense P → (⟨ P ⟩ → V') → V'
