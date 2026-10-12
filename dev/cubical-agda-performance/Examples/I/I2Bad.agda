{-# OPTIONS --safe --cubical --guardedness #-}
-- EXPECT: fail
-- I-2, bad: a transitivity combinator stated over proposition-valued records
-- (hProp), used at carrier types. Its implicits must be solved through the
-- projection ⟨_⟩; the carriers are found, but nothing determines the
-- proof-irrelevance component of each record. Agda 2.8.0 reports
--   error: [UnsolvedMetaVariables]
--   Unsolved metas at the following locations: ... (the application of ⇔ₚ-trans)
module Examples.I.I2Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (hProp)
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Data.Sigma

_⇔ₚ_ : hProp ℓ-zero → hProp ℓ-zero → Type
P ⇔ₚ Q = (⟨ P ⟩ → ⟨ Q ⟩) × (⟨ Q ⟩ → ⟨ P ⟩)

⇔ₚ-trans : {P Q R : hProp ℓ-zero} → P ⇔ₚ Q → Q ⇔ₚ R → P ⇔ₚ R
⇔ₚ-trans (f , f′) (g , g′) = (λ x → g (f x)) , (λ z → f′ (g′ z))

module _ (A B C : Type) where
  use : (A → B) × (B → A) → (B → C) × (C → B) → (A → C) × (C → A)
  use p q = ⇔ₚ-trans p q
