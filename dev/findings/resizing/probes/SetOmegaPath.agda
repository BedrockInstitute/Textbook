{-# OPTIONS --cubical --safe --guardedness #-}
-- EXPECT: fail
-- Probe 4b (expected to FAIL).
-- Even if Vω : Setω exists, its path type cannot be formed as a Type at any
-- level, so membership `∥ fiber ix z ∥` and the truth-value object of a
-- ZFStructure (which must be a `Type ℓΩ`) are unavailable.
module SetOmegaPath where

open import Agda.Primitive using ( Setω )
open import Cubical.Foundations.Prelude
open import SetOmegaData using ( Vω; sett )

Eq : Vω → Vω → Setω
Eq x y = x ≡ y
