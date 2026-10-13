{-# OPTIONS --cubical --safe #-}
-- Additions on top of layer 0's USheaf (𝔅 = U¬¬, isSheafU¬¬): sheaves vs null
-- propositions, V𝔅 as a sheaf, and classical case distinction into any
-- sheaf, in particular into U¬¬ itself (types and structures).  No axioms.
module Universe where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Functions.Logic using (isProp⟨⟩)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.Sum as ⊎ using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_)

open import Null
open import VB
open import USheaf

private variable ℓ : Level

-- A proposition is a sheaf exactly when it is null.
null→isSheaf : {ℓ₀ : Level} (Q : hProp ℓ) → isNull ℓ₀ Q → isSheaf ℓ₀ ⟨ Q ⟩
null→isSheaf Q n P d = isoToIsEquiv (iso (λ q _ → q) (n P d)
  (λ h → funExt λ _ → isProp⟨⟩ Q _ _) (λ _ → isProp⟨⟩ Q _ _))

isSheaf→null : {ℓ₀ : Level} (Q : hProp ℓ) → isSheaf ℓ₀ ⟨ Q ⟩ → isNull ℓ₀ Q
isSheaf→null Q s P d = glueS s P d

isSheafV𝔅 : isSheaf ℓ (V𝔅 ℓ)
isSheafV𝔅 = isNullV

module Case (ℓ₀ : Level) where

  decProp : hProp ℓ₀ → hProp ℓ₀
  decProp p = (⟨ p ⟩ ⊎ (¬ ⟨ p ⟩)) ,
              ⊎.isProp⊎ (isProp⟨⟩ p) (isPropΠ λ _ → ⊥.isProp⊥) λ x y → y x

  denseDec : (p : hProp ℓ₀) → ¬¬ ⟨ decProp p ⟩
  denseDec p k = k (inr λ x → k (inl x))

  -- Case distinction into any sheaf: elements, types and structures alike.
  caseSheaf : {Y : Type ℓ} → isSheaf ℓ₀ Y → (p : hProp ℓ₀) → (⟨ p ⟩ → Y) → (¬ ⟨ p ⟩ → Y) → Y
  caseSheaf s p f g = glueS s (decProp p) (denseDec p) (⊎.rec f g)

  caseSheaf-yes : {Y : Type ℓ} (s : isSheaf ℓ₀ Y) (p : hProp ℓ₀) (f : ⟨ p ⟩ → Y) (g : ¬ ⟨ p ⟩ → Y)
                  (x : ⟨ p ⟩) → caseSheaf s p f g ≡ f x
  caseSheaf-yes s p f g x = glueS-β s (decProp p) (denseDec p) (⊎.rec f g) (inl x)

  caseSheaf-no : {Y : Type ℓ} (s : isSheaf ℓ₀ Y) (p : hProp ℓ₀) (f : ⟨ p ⟩ → Y) (g : ¬ ⟨ p ⟩ → Y)
                 (y : ¬ ⟨ p ⟩) → caseSheaf s p f g ≡ g y
  caseSheaf-no s p f g y = glueS-β s (decProp p) (denseDec p) (⊎.rec f g) (inr y)

  -- Classical case distinction on types: values in the universe of sheaves.
  caseU : (ℓ' : Level) (p : hProp ℓ₀) → (⟨ p ⟩ → U¬¬ ℓ₀ ℓ') → (¬ ⟨ p ⟩ → U¬¬ ℓ₀ ℓ') → U¬¬ ℓ₀ ℓ'
  caseU ℓ' = caseSheaf (isSheafU¬¬ {ℓ₀} {ℓ'})
