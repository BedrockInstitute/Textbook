{-# OPTIONS --safe --cubical --guardedness #-}
-- C-19, good: the successor is one direct former, `sett` over the sum of the
-- old member type and a unit, so a membership witness meets one former.
module Examples.C.C19Good where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Data.Unit
open import Cubical.Data.Sum
open import Cubical.HITs.SetQuotients using ([_])
open import Examples.Common.Hierarchy

suc′ : 𝕍 → 𝕍
suc′ x = sett (Pres x ⊎ Unit) λ { (inl i) → ⟪ x ⟫↪ i ; (inr _) → x }

module _ (x : 𝕍) where
  mem₁ : ⟨ x ∈ₛ suc′ x ⟩
  mem₁ = [ inr tt ] , ∼refl x

  mem₂ : ⟨ suc′ x ∈ₛ suc′ (suc′ x) ⟩
  mem₂ = [ inr tt ] , ∼refl (suc′ x)
