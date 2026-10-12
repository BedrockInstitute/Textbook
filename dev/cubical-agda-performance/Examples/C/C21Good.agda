{-# OPTIONS --safe --cubical --guardedness #-}
-- C-21, good: the subset is carved out of `a` by separation, which reuses the
-- built carrier, and a membership is read through the separation axiom.
module Examples.C.C21Good where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (hProp)
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Examples.Common.Hierarchy

module _ (a : 𝕍) (ϕ : 𝕍 → hProp ℓ-zero) where
  carved : 𝕍
  carved = ⁅ a ∶ ϕ ⁆

  mem : (y : 𝕍) → ⟨ y ∈ₛ a ⟩ → ⟨ ϕ y ⟩ → ⟨ y ∈ₛ carved ⟩
  mem y ya ϕy = separation-ax a ϕ y .snd (ya , ϕy)
