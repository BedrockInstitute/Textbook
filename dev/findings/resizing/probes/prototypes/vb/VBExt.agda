{-# OPTIONS --cubical --safe #-}
module VBExt where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Functions.Logic using (isProp⟨⟩)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)

open import Null
open import VB

private variable ℓ : Level

_∈ₜ_ : V𝔅 ℓ → V𝔅 ℓ → Type (ℓ-suc ℓ)
z ∈ₜ x = ⟨ fst (z ∈ x) ⟩

-- x ≡ y is null for small dense propositions (by the sep constructor).
isNull≡ : (x y : V𝔅 ℓ) → isNull ℓ ((x ≡ y) , trunc x y)
isNull≡ x y P d f = sep P d x y f

-- Extensionality, constructively: no resizing, no LEM.
Ext : V𝔅 ℓ → V𝔅 ℓ → Type (ℓ-suc ℓ)
Ext x y = (∀ z → z ∈ₜ x → z ∈ₜ y) → (∀ z → z ∈ₜ y → z ∈ₜ x) → x ≡ y

isPropExt : (x y : V𝔅 ℓ) → isProp (Ext x y)
isPropExt x y = isPropΠ2 λ _ _ → trunc x y

nullExt : (x y : V𝔅 ℓ) → isNull ℓ (Ext x y , isPropExt x y)
nullExt x y P d f s t = sep P d x y λ p → f p s t

extensionality : (x y : V𝔅 ℓ) → Ext x y
extensionality {ℓ} = elimNull (λ x → (∀ y → Ext x y) , isPropΠ λ y → isPropExt x y)
  (λ x P d f y → nullExt x y P d (λ p → f p y))
  λ X ix _ → elimNull (λ y → Ext (sett X ix) y , isPropExt (sett X ix) y)
    (λ y → nullExt (sett X ix) y)
    λ Y iy _ s t → seteq X Y ix iy
      (λ a → s (ix a) ∣ a , refl ∣ᶜ)
      (λ b → t (iy b) ∣ b , refl ∣ᶜ)

-- Non-triviality: ∅ ≠ {∅}.
∅ : V𝔅 ℓ
∅ {ℓ} = sett (⊥.⊥* {ℓ}) λ ()

⟅_⟆ : V𝔅 ℓ → V𝔅 ℓ
⟅_⟆ {ℓ} x = sett (Unit* {ℓ}) λ _ → x

∉∅ : (z : V𝔅 ℓ) → ¬ (z ∈ₜ ∅)
∉∅ z m = ∥∥ᶜ→¬¬ m λ { (() , _) }

∅≢⟅∅⟆ : ¬ (∅ {ℓ} ≡ ⟅ ∅ ⟆)
∅≢⟅∅⟆ e = ∉∅ ∅ (subst (λ x → ∅ ∈ₜ x) (sym e) ∣ tt* , refl ∣ᶜ)
