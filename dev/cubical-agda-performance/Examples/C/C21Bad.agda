{-# OPTIONS --safe --cubical --guardedness #-}
-- C-21, bad: a subset of `a` is built as the image of a family over the
-- carved index (replacement over separation), a fresh presentation, and a
-- membership in it is read through the replacement axiom.
module Examples.C.C21Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (hProp)
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
open import Examples.Common.Hierarchy

module _ (a : 𝕍) (ϕ : 𝕍 → hProp ℓ-zero) where
  image : 𝕍
  image = ⁅ (λ y → y) ∣ ⁅ a ∶ ϕ ⁆ ⁆

  mem : (y : 𝕍) → ⟨ y ∈ₛ a ⟩ → ⟨ ϕ y ⟩ → ⟨ y ∈ₛ image ⟩
  mem y ya ϕy = replacement-ax (λ y → y) ⁅ a ∶ ϕ ⁆ y .snd
    ∣ y , separation-ax a ϕ y .snd (ya , ϕy) , refl ∣₁
