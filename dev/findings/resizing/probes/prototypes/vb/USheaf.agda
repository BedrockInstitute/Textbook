{-# OPTIONS --cubical --safe #-}
-- The universe of ¬¬-sheaves is itself a ¬¬-sheaf (uses univalence, no axioms).
module USheaf where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
open import Cubical.Functions.Logic using (isProp⟨⟩)
open import Null

private variable ℓ ℓ' : Level

-- Y is an ℓ₀-sheaf: constant maps into Y along small dense props are equivalences.
isSheaf : (ℓ₀ : Level) → Type ℓ → Type (ℓ-max ℓ (ℓ-suc ℓ₀))
isSheaf ℓ₀ Y = (P : hProp ℓ₀) → ¬¬ ⟨ P ⟩ → isEquiv (λ (y : Y) (_ : ⟨ P ⟩) → y)

isPropIsSheaf : (ℓ₀ : Level) (Y : Type ℓ) → isProp (isSheaf ℓ₀ Y)
isPropIsSheaf ℓ₀ Y = isPropΠ2 λ _ _ → isPropIsEquiv _

-- The universe of sheaves (types living at ℓ-max ℓ₀ ℓ so that Π over P stays inside).
U¬¬ : (ℓ₀ ℓ : Level) → Type (ℓ-max (ℓ-suc ℓ₀) (ℓ-suc ℓ))
U¬¬ ℓ₀ ℓ = Σ[ Y ∈ Type (ℓ-max ℓ₀ ℓ) ] isSheaf ℓ₀ Y

module _ {ℓ₀ : Level} where

  -- Gluing in a single sheaf, extracted from the equivalence.
  glueS : {Y : Type ℓ} → isSheaf ℓ₀ Y → (P : hProp ℓ₀) → ¬¬ ⟨ P ⟩ → (⟨ P ⟩ → Y) → Y
  glueS s P d = invIsEq (s P d)

  glueS-β : {Y : Type ℓ} (s : isSheaf ℓ₀ Y) (P : hProp ℓ₀) (d : ¬¬ ⟨ P ⟩)
            (h : ⟨ P ⟩ → Y) (p : ⟨ P ⟩) → glueS s P d h ≡ h p
  glueS-β s P d h p i = secIsEq (s P d) h i p

  -- Π of sheaves (indexed by any type) is a sheaf.
  isSheafΠ : {A : Type ℓ'} {B : A → Type ℓ} → (∀ a → isSheaf ℓ₀ (B a))
           → isSheaf ℓ₀ ((a : A) → B a)
  isSheafΠ {B = B} s P d = isoToIsEquiv (iso _ inv sec ret)
    where
      inv : (⟨ P ⟩ → (a : _) → B a) → (a : _) → B a
      inv h a = glueS (s a) P d (λ p → h p a)
      sec : ∀ h → (λ _ → inv h) ≡ h
      sec h = funExt λ p → funExt λ a → glueS-β (s a) P d (λ p → h p a) p
      ret : ∀ f → inv (λ _ → f) ≡ f
      ret f = funExt λ a → retIsEq (s a P d) (f a)

  -- The key theorem: U¬¬ is a sheaf.  Glue = Π over the dense proposition.
  isSheafU¬¬ : isSheaf ℓ₀ (U¬¬ ℓ₀ ℓ)
  isSheafU¬¬ {ℓ} P d = isoToIsEquiv (iso _ glueU sec ret)
    where
      glueU : (⟨ P ⟩ → U¬¬ ℓ₀ ℓ) → U¬¬ ℓ₀ ℓ
      glueU F = ((p : ⟨ P ⟩) → fst (F p)) , isSheafΠ (λ p → snd (F p))

      -- with a proof p in hand, Π over the proposition P collapses to F p
      collapse : (F : ⟨ P ⟩ → U¬¬ ℓ₀ ℓ) (p : ⟨ P ⟩) → fst (glueU F) ≃ fst (F p)
      collapse F p = isoToEquiv (iso (λ k → k p)
        (λ y p' → subst (λ q → fst (F q)) (isProp⟨⟩ P p p') y)
        (λ y → cong (λ e → subst (λ q → fst (F q)) e y) (isProp→isSet (isProp⟨⟩ P) p p _ refl)
               ∙ substRefl {B = λ q → fst (F q)} y)
        (λ k → funExt λ p' → fromPathP (cong k (isProp⟨⟩ P p p'))))

      sec : ∀ F → (λ _ → glueU F) ≡ F
      sec F = funExt λ p → Σ≡Prop (isPropIsSheaf ℓ₀) (ua (collapse F p))

      -- for a constant family, Π over P is the sheaf condition of Y itself
      ret : ∀ Y → glueU (λ _ → Y) ≡ Y
      ret (Y , sY) = Σ≡Prop (isPropIsSheaf ℓ₀) (ua (invEquiv (_ , sY P d)))
