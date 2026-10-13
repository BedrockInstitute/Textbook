{-# OPTIONS --safe --cubical --guardedness #-}
-- C-20, bad: memberships in a comprehension over a small index are stated
-- through the representation, `_∈ₛ_`, whose witness is an element of the
-- member type (a quotient of the index type) and a bisimilarity proof.
module Examples.C.C20Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.HITs.SetQuotients using ([_])
open import Examples.Common.Hierarchy

module _ (X : Type) (F : X → 𝕍) where
  mem : (m : X) → ⟨ F m ∈ₛ sett X F ⟩
  mem m = [ m ] , ∼refl (F m)

  mem-union : (m : X) (i : Pres (F m)) → ⟨ ⟪ F m ⟫↪ i ∈ₛ ⋃ (sett X F) ⟩
  mem-union m i = [ [ m ] , i ] , ∼refl (⟪ F m ⟫↪ i)
