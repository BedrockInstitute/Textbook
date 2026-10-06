{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe: can the sheaf hierarchy use ♯ ∥ fiber ∥₁ in its seteq constructor?
module PositivityProbe where

open import Base.Prelude
open import Base.Sheaf using ( ♯[_] )
open import Cubical.Foundations.Equiv using ( fiber )

data W (ℓ : Level) : Type (ℓ-suc ℓ) where
  sett  : (X : Type ℓ) → (X → W ℓ) → W ℓ
  seteq : (X Y : Type ℓ) (ix : X → W ℓ) (iy : Y → W ℓ)
        → ((a : X) → ♯[ ℓ ] ∥ fiber iy (ix a) ∥₁)
        → ((b : Y) → ♯[ ℓ ] ∥ fiber ix (iy b) ∥₁)
        → sett X ix ≡ sett Y iy
  trunc : isSet (W ℓ)
