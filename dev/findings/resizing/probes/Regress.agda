{-# OPTIONS --cubical --safe --guardedness #-}
-- EXPECT: fail
-- Probe (2026-10-12, round 3, item F(a)): a gluing constructor along irrefutable
-- propositions of level ℓ+1 cannot be added to a HIT of level ℓ+1.  This file is
-- EXPECTED TO FAIL with a universe error; the error message is the evidence.
open import Base.Prelude
module Regress {ℓ : Level} where

open import Base.DoubleNegationSheaf using ( isIrrefutable )

data V⁺⁺ : Type (ℓ-suc ℓ) where
  sett  : (X : Type ℓ) → (X → V⁺⁺) → V⁺⁺
  glue⁺ : (P : hProp (ℓ-suc ℓ)) → isIrrefutable ⟨ P ⟩ → (⟨ P ⟩ → V⁺⁺) → V⁺⁺
