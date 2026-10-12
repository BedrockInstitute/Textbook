{-# OPTIONS --safe --cubical --guardedness #-}
-- C-20, good: memberships are stated as existentials over the small index,
-- which is definitionally the comprehension's fiber, and proved by the index
-- and `refl`.
module Examples.C.C20Good where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Data.Sigma
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
open import Examples.Common.Hierarchy

module _ (X : Type) (F : X → 𝕍) where
  mem : (m : X) → ⟨ F m ∈ sett X F ⟩
  mem m = ∣ m , refl ∣₁

  mem-union : (m : X) (w : 𝕍) → ⟨ w ∈ F m ⟩ → ∃[ m′ ∈ X ] ⟨ w ∈ F m′ ⟩
  mem-union m w h = ∣ m , h ∣₁
