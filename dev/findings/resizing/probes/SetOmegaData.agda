{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe 4a. Can a cumulative hierarchy over all universe levels be declared in Setω?
module SetOmegaData where

open import Agda.Primitive using ( Setω )
open import Cubical.Foundations.Prelude

data Vω : Setω where
  sett : {ℓ : Level} (X : Type ℓ) → (X → Vω) → Vω

-- a level-indexed rank is available ...
levelOf : Vω → Level
levelOf (sett {ℓ} X ix) = ℓ
