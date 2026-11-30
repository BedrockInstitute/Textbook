{-# OPTIONS --cubical --safe --guardedness #-}
-- Smoke test: do the copied interfaces load without recompilation?
open import Base.Prelude
module Smoke {ℓ : Level} where
open import V.Model {ℓ} using ( V⊨ZF )
open import Base.Resizing using ( NullResizing; Ω♯Resizing )
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( 𝒮ᵥ )

ok : NullResizing ℓ → Ω♯Resizing ℓ → FOL.ZFModel.isZFModel 𝒮ᵥ
ok = V⊨ZF
