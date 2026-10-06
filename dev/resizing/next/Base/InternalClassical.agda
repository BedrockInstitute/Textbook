{-# OPTIONS --cubical --safe --guardedness #-}
module Base.InternalClassical where

open import Base.Prelude
open import Base.Impredicativity using ( Resizing; ΩResizing; ΩResizing→Resizing )
open import Base.Null
open import Base.Sheaf


------------------------------------------------------------------------
-- Under resizing from ℓ₁ to ℓ₀, null propositions at level ℓ₁ are
-- exactly the ¬¬-stable ones, and classical reasoning becomes available
-- for every null goal.

module Classical {ℓ₁ ℓ₀ : Level} (r : Resizing ℓ₁ ℓ₀) where

  null→stable : (Q : hProp ℓ₁) → isNull ℓ₀ Q → ⟨ ¬ ¬ Q ⟩ → ⟨ Q ⟩
  null→stable Q n nnq = n R dR (invEq e)
    where
    R : hProp ℓ₀
    R = r Q .fst
    e : ⟨ Q ⟩ ≃ ⟨ R ⟩
    e = r Q .snd
    dR : isDense R
    dR nr = nnq λ q → nr (equivFun e q)

  stable↔null : (Q : hProp ℓ₁)
              → ((⟨ ¬ ¬ Q ⟩ → ⟨ Q ⟩) → isNull ℓ₀ Q) × (isNull ℓ₀ Q → ⟨ ¬ ¬ Q ⟩ → ⟨ Q ⟩)
  stable↔null Q = stable→null ℓ₀ Q , null→stable Q

  -- The double-negated existential is the sheaf existential.
  ¬¬→∥∥♯ : {X : Type ℓ₁} → ⟨ ¬ ¬ (∥ X ∥₁ , squash₁) ⟩ → ∥ X ∥♯[ ℓ₀ ]
  ¬¬→∥∥♯ {X} nnx = dense♯ R dR (λ q → rec₁ squash♯ ∣_∣♯ (invEq e q))
    where
    R : hProp ℓ₀
    R = r (∥ X ∥₁ , squash₁) .fst
    e : ∥ X ∥₁ ≃ ⟨ R ⟩
    e = r (∥ X ∥₁ , squash₁) .snd
    dR : isDense R
    dR nr = nnx λ x → nr (equivFun e x)

  -- Excluded middle, internally.
  excluded-middle : (Q : hProp ℓ₁) → ∥ ⟨ Q ⟩ ⊎ ⟨ ¬ Q ⟩ ∥♯[ ℓ₀ ]
  excluded-middle Q = ¬¬→∥∥♯ λ k → k ∣ inr (λ q → k ∣ inl q ∣₁) ∣₁

  -- Case analysis on any proposition, towards any null goal.
  byCases : ∀ {ℓ'} (Q : hProp ℓ₁) (Z : hProp ℓ') → isNull ℓ₀ Z
          → (⟨ Q ⟩ → ⟨ Z ⟩) → (⟨ ¬ Q ⟩ → ⟨ Z ⟩) → ⟨ Z ⟩
  byCases Q Z nZ f g = rec♯ Z nZ (⊎-rec f g) (excluded-middle Q)

  -- Definite description in a sheaf: a sheaf-unique element exists as data.
  module _ {Y : Type ℓ₁} (sY : isSheaf ℓ₀ Y) (φ : Y → hProp ℓ₁)
           (nφ : (y : Y) → isNull ℓ₀ (φ y))
           (unique : (y y' : Y) → ⟨ φ y ⟩ → ⟨ φ y' ⟩ → y ≡ y') where

    private
      D : hProp ℓ₁
      D = (Σ[ y ∶ Y ] ⟨ φ y ⟩) , λ (y , p) (y' , p') →
            Σ≡Prop (λ z → ⟨ φ z ⟩isProp) (unique y y' p p')

    extract : ∥ Σ[ y ∶ Y ] ⟨ φ y ⟩ ∥♯[ ℓ₀ ] → Σ[ y ∶ Y ] ⟨ φ y ⟩
    extract t = y₀ , nφ y₀ R dR (λ q → subst (λ z → ⟨ φ z ⟩) (sym (glueSheaf-β sY R dR pick q))
                                               (invEq e q .snd))
      where
      R : hProp ℓ₀
      R = r D .fst
      e : ⟨ D ⟩ ≃ ⟨ R ⟩
      e = r D .snd
      dR : isDense R
      dR nr = ∥∥♯→¬¬ t λ s → rec₁ isProp⊥ (λ w → nr (equivFun e w)) s
      pick : ⟨ R ⟩ → Y
      pick q = invEq e q .fst
      y₀ : Y
      y₀ = glueSheaf sY R dR pick

------------------------------------------------------------------------
-- Theorem 0: assuming ΩResizing, every null truth value obeys the law of
-- excluded middle and double-negation elimination.

module _ {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
  open Classical (ΩResizing→Resizing Ωr)
  open Connectives {ℓ}

  internal-excluded-middle : (Q : Ω♯ ℓ) → ⟨ (Q ∨♯ ¬♯ Q) .fst ⟩
  internal-excluded-middle Q =
    map♯ (⊎-rec inl (λ nq → inr λ q → ⊥₀-rec (nq q))) (excluded-middle (Q .fst))

  internal-double-negation : (Q : Ω♯ ℓ) → ⟨ (¬♯ ¬♯ Q ⇒♯ Q) .fst ⟩
  internal-double-negation Q nnq =
    null→stable (Q .fst) (Q .snd) λ nq → ⊥*-rec (nnq λ q → lift (nq q))
