{-# OPTIONS --cubical --safe #-}
-- Layer 0, part 1: null propositions and the sheaf existential, no axioms.
module Null where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Functions.Logic using (⇔toPath; isProp⟨⟩)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)

private variable ℓ ℓ' ℓx ℓy : Level

infix 3 ¬¬_
¬¬_ : Type ℓ → Type ℓ
¬¬ A = ¬ (¬ A)

-- A proposition is ℓ₀-null if it is closed under gluing along every
-- small ¬¬-dense proposition.  Predicative stand-in for ¬¬-stability.
isNull : (ℓ₀ : Level) → hProp ℓ → Type (ℓ-max ℓ (ℓ-suc ℓ₀))
isNull ℓ₀ Q = (P : hProp ℓ₀) → ¬¬ ⟨ P ⟩ → (⟨ P ⟩ → ⟨ Q ⟩) → ⟨ Q ⟩

isPropIsNull : (ℓ₀ : Level) (Q : hProp ℓ) → isProp (isNull ℓ₀ Q)
isPropIsNull ℓ₀ Q = isPropΠ3 λ _ _ _ → isProp⟨⟩ Q

NProp : (ℓ₀ ℓ : Level) → Type (ℓ-max (ℓ-suc ℓ) (ℓ-suc ℓ₀))
NProp ℓ₀ ℓ = Σ[ Q ∈ hProp (ℓ-max ℓ₀ ℓ) ] isNull ℓ₀ Q

isSetNProp : (ℓ₀ ℓ : Level) → isSet (NProp ℓ₀ ℓ)
isSetNProp ℓ₀ ℓ = isSetΣ isSetHProp λ Q → isProp→isSet (isPropIsNull ℓ₀ Q)

NProp≡ : {ℓ₀ ℓ : Level} {A B : NProp ℓ₀ ℓ} → (⟨ fst A ⟩ → ⟨ fst B ⟩) → (⟨ fst B ⟩ → ⟨ fst A ⟩) → A ≡ B
NProp≡ {ℓ₀ = ℓ₀} f g = Σ≡Prop (isPropIsNull ℓ₀) (⇔toPath f g)

-- ¬¬-stable propositions are null for every ℓ₀ (constructive).
stable→null : (ℓ₀ : Level) (Q : hProp ℓ) → (¬¬ ⟨ Q ⟩ → ⟨ Q ⟩) → isNull ℓ₀ Q
stable→null ℓ₀ Q st P d f = st λ nq → d λ p → nq (f p)

-- Null propositions are closed under Π (the ∀ of the sheaf logic).
nullΠ : (ℓ₀ : Level) {A : Type ℓ'} (Q : A → hProp ℓ)
      → ((a : A) → isNull ℓ₀ (Q a))
      → isNull ℓ₀ ((∀ a → ⟨ Q a ⟩) , isPropΠ λ a → isProp⟨⟩ (Q a))
nullΠ ℓ₀ Q n P d f a = n a P d λ p → f p a

-- Gluing data into NProp itself: NProp is null, i.e. a ¬¬-sheaf of truth values.
glueN : {ℓ₀ ℓ : Level} (P : hProp ℓ₀) → ¬¬ ⟨ P ⟩ → (⟨ P ⟩ → NProp ℓ₀ ℓ) → NProp ℓ₀ ℓ
glueN {ℓ₀ = ℓ₀} P d h =
  ((∀ p → ⟨ fst (h p) ⟩) , isPropΠ λ p → isProp⟨⟩ (fst (h p))) ,
  nullΠ ℓ₀ (λ p → fst (h p)) (λ p → snd (h p))

glueN-β : {ℓ₀ ℓ : Level} (P : hProp ℓ₀) (d : ¬¬ ⟨ P ⟩) (h : ⟨ P ⟩ → NProp ℓ₀ ℓ) (p : ⟨ P ⟩)
        → glueN {ℓ₀} {ℓ} P d h ≡ h p
glueN-β {ℓ₀} {ℓ} P d h p =
  NProp≡ {ℓ₀} {ℓ} (λ k → k p) (λ x p' → subst (λ q → ⟨ fst (h q) ⟩) (isProp⟨⟩ P p p') x)

sepN : {ℓ₀ ℓ : Level} (P : hProp ℓ₀) → ¬¬ ⟨ P ⟩ → (A B : NProp ℓ₀ ℓ)
     → (⟨ P ⟩ → A ≡ B) → A ≡ B
sepN {ℓ₀} {ℓ} P d A B k =
  NProp≡ {ℓ₀} {ℓ} (λ a → snd B P d λ p → transport (cong (λ X → ⟨ fst X ⟩) (k p)) a)
         (λ b → snd A P d λ p → transport (cong (λ X → ⟨ fst X ⟩) (sym (k p))) b)

-- The sheaf existential: propositional truncation, ¬¬-sheafified along
-- small dense propositions.  Strictly positive in X, unlike ¬¬ X.
data ∥_∥ᶜ[_] (X : Type ℓx) (ℓ₀ : Level) : Type (ℓ-max ℓx (ℓ-suc ℓ₀)) where
  ∣_∣ᶜ   : X → ∥ X ∥ᶜ[ ℓ₀ ]
  squashᶜ : isProp ∥ X ∥ᶜ[ ℓ₀ ]
  denseᶜ  : (P : hProp ℓ₀) → ¬¬ ⟨ P ⟩ → (⟨ P ⟩ → ∥ X ∥ᶜ[ ℓ₀ ]) → ∥ X ∥ᶜ[ ℓ₀ ]

∥_∥ᶜₚ[_] : (X : Type ℓx) (ℓ₀ : Level) → hProp (ℓ-max ℓx (ℓ-suc ℓ₀))
∥ X ∥ᶜₚ[ ℓ₀ ] = ∥ X ∥ᶜ[ ℓ₀ ] , squashᶜ

isNull∥∥ᶜ : {ℓ₀ : Level} (X : Type ℓx) → isNull ℓ₀ ∥ X ∥ᶜₚ[ ℓ₀ ]
isNull∥∥ᶜ X = denseᶜ

-- Eliminator into null propositions.
recᶜ : {ℓ₀ : Level} {X : Type ℓx} (Q : hProp ℓy) → isNull ℓ₀ Q
     → (X → ⟨ Q ⟩) → ∥ X ∥ᶜ[ ℓ₀ ] → ⟨ Q ⟩
recᶜ Q n f ∣ x ∣ᶜ = f x
recᶜ Q n f (squashᶜ a b i) = isProp⟨⟩ Q (recᶜ Q n f a) (recᶜ Q n f b) i
recᶜ Q n f (denseᶜ P d h) = n P d λ p → recᶜ Q n f (h p)

bindᶜ : {ℓ₀ : Level} {X : Type ℓx} {Y : Type ℓy}
      → ∥ X ∥ᶜ[ ℓ₀ ] → (X → ∥ Y ∥ᶜ[ ℓ₀ ]) → ∥ Y ∥ᶜ[ ℓ₀ ]
bindᶜ {Y = Y} t f = recᶜ ∥ Y ∥ᶜₚ[ _ ] (isNull∥∥ᶜ Y) f t

-- One direction is free: the sheaf existential implies the ¬¬-existential.
∥∥ᶜ→¬¬ : {ℓ₀ : Level} {X : Type ℓx} → ∥ X ∥ᶜ[ ℓ₀ ] → ¬¬ X
∥∥ᶜ→¬¬ {X = X} = recᶜ ((¬¬ X) , isPropΠ λ _ → ⊥.isProp⊥)
                       (stable→null _ ((¬¬ X) , isPropΠ λ _ → ⊥.isProp⊥)
                          λ nnn nx → nnn λ nn → nn nx)
                       λ x nx → nx x
