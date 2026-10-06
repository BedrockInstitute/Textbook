{-# OPTIONS --cubical --safe #-}
-- The sheaf logic of V𝔅: null truth values are closed under the connectives,
-- and ∈-induction holds for every null predicate.  No axioms.
module Logic where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Functions.Logic using (isProp⟨⟩)
open import Cubical.Data.Empty as ⊥ using (⊥; ⊥*)
open import Cubical.Data.Empty.Properties using (isProp⊥*)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_)
open import Cubical.Relation.Nullary using (¬_)

open import Null
open import VB
open import VBExt

private variable ℓ ℓ' ℓa ℓb ℓ₀ : Level

------------------------------------------------------------------------
-- Truth values of the model: null propositions at level ℓ+1.

TV : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
TV ℓ = NProp ℓ (ℓ-suc ℓ)

T : TV ℓ → Type (ℓ-suc ℓ)
T A = ⟨ fst A ⟩

isPropT : (A : TV ℓ) → isProp (T A)
isPropT A = isProp⟨⟩ (fst A)

TV≡ : {A B : TV ℓ} → (T A → T B) → (T B → T A) → A ≡ B
TV≡ {ℓ} = NProp≡ {ℓ} {ℓ-suc ℓ}

------------------------------------------------------------------------
-- Closure of nullness.

null× : (A : hProp ℓa) (B : hProp ℓb) → isNull ℓ₀ A → isNull ℓ₀ B
      → isNull ℓ₀ ((⟨ A ⟩ × ⟨ B ⟩) , isProp× (isProp⟨⟩ A) (isProp⟨⟩ B))
null× A B nA nB P d f = nA P d (λ p → fst (f p)) , nB P d (λ p → snd (f p))

null→ : (A : Type ℓa) (B : hProp ℓb) → isNull ℓ₀ B
      → isNull ℓ₀ ((A → ⟨ B ⟩) , isPropΠ λ _ → isProp⟨⟩ B)
null→ A B nB P d f a = nB P d λ p → f p a

null⊥ : isNull ℓ₀ (⊥* {ℓ} , isProp⊥*)
null⊥ P d f = ⊥.rec (d λ p → ⊥.rec* (f p))

null¬ : (A : Type ℓa) → isNull ℓ₀ ((¬ A) , isPropΠ λ _ → ⊥.isProp⊥)
null¬ A = stable→null _ (_ , isPropΠ λ _ → ⊥.isProp⊥) λ nnn a → nnn λ na → na a

------------------------------------------------------------------------
-- The connectives on TV ℓ.

infixr 6 _∧ᶜ_
infixr 5 _∨ᶜ_
infixr 4 _⇒ᶜ_

_∧ᶜ_ : TV ℓ → TV ℓ → TV ℓ
A ∧ᶜ B = ((T A × T B) , isProp× (isPropT A) (isPropT B)) , null× (fst A) (fst B) (snd A) (snd B)

_∨ᶜ_ : TV ℓ → TV ℓ → TV ℓ
_∨ᶜ_ {ℓ} A B = ∥ T A ⊎ T B ∥ᶜₚ[ ℓ ] , isNull∥∥ᶜ _

_⇒ᶜ_ : TV ℓ → TV ℓ → TV ℓ
A ⇒ᶜ B = ((T A → T B) , isPropΠ λ _ → isPropT B) , null→ (T A) (fst B) (snd B)

⊥ᶜ : TV ℓ
⊥ᶜ = (⊥* , isProp⊥*) , null⊥

∃ᶜ : {X : Type (ℓ-suc ℓ)} → (X → TV ℓ) → TV ℓ
∃ᶜ {ℓ = ℓ} {X = X} F = ∥ Σ[ x ∈ X ] T (F x) ∥ᶜₚ[ ℓ ] , isNull∥∥ᶜ _

∀ᶜ : {X : Type (ℓ-suc ℓ)} → (X → TV ℓ) → TV ℓ
∀ᶜ F = ((∀ x → T (F x)) , isPropΠ λ x → isPropT (F x)) , nullΠ _ (λ x → fst (F x)) (λ x → snd (F x))

_≈ᶜ_ : V𝔅 ℓ → V𝔅 ℓ → TV ℓ
x ≈ᶜ y = ((x ≡ y) , trunc x y) , isNull≡ x y

_⊆ᶜ_ : V𝔅 ℓ → V𝔅 ℓ → TV ℓ
x ⊆ᶜ y = ∀ᶜ λ z → (z ∈ x) ⇒ᶜ (z ∈ y)

_⊆_ : V𝔅 ℓ → V𝔅 ℓ → Type (ℓ-suc ℓ)
x ⊆ y = T (x ⊆ᶜ y)

------------------------------------------------------------------------
-- ∈-induction (Foundation) for every null predicate.

∈-ind : (Z : V𝔅 ℓ → hProp ℓ') → (∀ s → isNull ℓ (Z s))
      → (∀ x → (∀ y → y ∈ₜ x → ⟨ Z y ⟩) → ⟨ Z x ⟩) → ∀ x → ⟨ Z x ⟩
∈-ind Z nZ step = elimNull Z nZ λ X ix ih →
  step (sett X ix) λ y m → recᶜ (Z y) (nZ y) (λ (a , p) → subst (λ u → ⟨ Z u ⟩) p (ih a)) m

∈-indᶜ : (Z : V𝔅 ℓ → TV ℓ) → (∀ x → (∀ y → y ∈ₜ x → T (Z y)) → T (Z x)) → ∀ x → T (Z x)
∈-indᶜ Z = ∈-ind (λ x → fst (Z x)) (λ x → snd (Z x))
