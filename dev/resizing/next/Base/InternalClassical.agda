{-# OPTIONS --cubical --safe --guardedness #-}
module Base.InternalClassical where

open import Base.Prelude
open import Base.Impredicativity using ( Resizing; ΩResizing; ΩResizing→Resizing )
open import Base.Sheaf

open import Cubical.Foundations.Prelude using ( fromPathP; substRefl )
open import Cubical.Foundations.Equiv using ( invEquiv )
open import Cubical.Foundations.Univalence using ( ua )

------------------------------------------------------------------------
-- Classical case distinction into any sheaf.  No axiom is needed:
-- ⟨ P ⟩ ⊎ ¬ P is always dense.

module _ {ℓ₀ : Level} (P : hProp ℓ₀) where

  decProp : hProp ℓ₀
  decProp = (⟨ P ⟩ ⊎ ⟨ ¬ P ⟩) , isPropDec′
    where
    isPropDec′ : isProp (⟨ P ⟩ ⊎ ⟨ ¬ P ⟩)
    isPropDec′ (inl x) (inl y) = cong inl (⟨ P ⟩isProp x y)
    isPropDec′ (inl x) (inr ny) = ⊥₀-rec (ny x)
    isPropDec′ (inr nx) (inl y) = ⊥₀-rec (nx y)
    isPropDec′ (inr nx) (inr ny) = cong inr (⟨ ¬ P ⟩isProp nx ny)

  denseDec : isDense decProp
  denseDec k = k (inr λ x → k (inl x))

  module _ {ℓ} {Y : Type ℓ} (s : isSheaf ℓ₀ Y) (f : ⟨ P ⟩ → Y) (g : ⟨ ¬ P ⟩ → Y) where

    caseSheaf : Y
    caseSheaf = glueSheaf s decProp denseDec (⊎-rec f g)

    caseSheaf-yes : (x : ⟨ P ⟩) → caseSheaf ≡ f x
    caseSheaf-yes x = glueSheaf-β s decProp denseDec (⊎-rec f g) (inl x)

    caseSheaf-no : (y : ⟨ ¬ P ⟩) → caseSheaf ≡ g y
    caseSheaf-no y = glueSheaf-β s decProp denseDec (⊎-rec f g) (inr y)

------------------------------------------------------------------------
-- The universe of sheaves is itself a sheaf, so case distinction also
-- defines types and structures.

𝔅 : (ℓ₀ ℓ : Level) → Type (ℓ-max (ℓ-suc ℓ₀) (ℓ-suc ℓ))
𝔅 ℓ₀ ℓ = Σ[ Y ∶ Type (ℓ-max ℓ₀ ℓ) ] isSheaf ℓ₀ Y

module _ (ℓ₀ ℓ : Level) where

  private
    collapse : (P : hProp ℓ₀) (F : ⟨ P ⟩ → 𝔅 ℓ₀ ℓ) (p : ⟨ P ⟩)
             → ((q : ⟨ P ⟩) → F q .fst) ≃ F p .fst
    collapse P F p = isoToEquiv (iso (λ k → k p)
      (λ y q → subst (λ r → F r .fst) (⟨ P ⟩isProp p q) y)
      (λ y → cong (λ e → subst (λ r → F r .fst) e y) (isProp→isSet ⟨ P ⟩isProp p p _ refl)
             ∙ substRefl {B = λ r → F r .fst} y)
      (λ k → funExt λ q → fromPathP (cong k (⟨ P ⟩isProp p q))))

  glue𝔅 : (P : hProp ℓ₀) → isDense P → (⟨ P ⟩ → 𝔅 ℓ₀ ℓ) → 𝔅 ℓ₀ ℓ
  glue𝔅 P d F = ((p : ⟨ P ⟩) → F p .fst) , isSheafΠ (λ p → F p .snd)

  isSheaf𝔅 : isSheaf ℓ₀ (𝔅 ℓ₀ ℓ)
  isSheaf𝔅 P d = isoToEquiv (iso (λ Y _ → Y) (glue𝔅 P d) sec ret) .snd
    where
    sec : (F : ⟨ P ⟩ → 𝔅 ℓ₀ ℓ) → (λ _ → glue𝔅 P d F) ≡ F
    sec F = funExt λ p → Σ≡Prop (isPropIsSheaf ℓ₀) (ua (collapse P F p))
    ret : (Y : 𝔅 ℓ₀ ℓ) → glue𝔅 P d (λ _ → Y) ≡ Y
    ret (Y , sY) = Σ≡Prop (isPropIsSheaf ℓ₀) (ua (invEquiv ((λ y _ → y) , sY P d)))

------------------------------------------------------------------------
-- Under resizing from ℓ₁ to ℓ₀, sheaf propositions at level ℓ₁ are
-- exactly the stable ones, and classical reasoning is available towards
-- every sheaf goal.

module Classical {ℓ₁ ℓ₀ : Level} (r : Resizing ℓ₁ ℓ₀) where

  sheaf→stable : (Q : hProp ℓ₁) → isSheaf ℓ₀ ⟨ Q ⟩ → ⟨ ¬ ¬ Q ⟩ → ⟨ Q ⟩
  sheaf→stable Q sQ nnq = glueSheaf sQ R dR (invEq e)
    where
    R : hProp ℓ₀
    R = r Q .fst
    e : ⟨ Q ⟩ ≃ ⟨ R ⟩
    e = r Q .snd
    dR : isDense R
    dR nr = nnq λ q → nr (equivFun e q)

  stable↔sheaf : (Q : hProp ℓ₁)
               → ((⟨ ¬ ¬ Q ⟩ → ⟨ Q ⟩) → isSheaf ℓ₀ ⟨ Q ⟩)
               × (isSheaf ℓ₀ ⟨ Q ⟩ → ⟨ ¬ ¬ Q ⟩ → ⟨ Q ⟩)
  stable↔sheaf Q = stable→sheaf ℓ₀ Q , sheaf→stable Q

  -- The double-negated existential is the sheafified one.
  ¬¬→∥∥♯ : {X : Type ℓ₁} → ⟨ ¬ ¬ (∥ X ∥₁ , squash₁) ⟩ → ∥ X ∥♯[ ℓ₀ ]
  ¬¬→∥∥♯ {X} nnx = glue R dR (λ q → η (invEq e q))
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

  -- Case analysis on any proposition, towards any sheaf goal.
  byCases : ∀ {ℓ'} (Q : hProp ℓ₁) (Z : hProp ℓ') → isSheaf ℓ₀ ⟨ Z ⟩
          → (⟨ Q ⟩ → ⟨ Z ⟩) → (⟨ ¬ Q ⟩ → ⟨ Z ⟩) → ⟨ Z ⟩
  byCases Q Z sZ f g = rec♯ Z sZ (⊎-rec f g) (excluded-middle Q)

  -- Definite description in a sheaf: a unique element given by the sheaf
  -- existential exists as data.
  module _ {Y : Type ℓ₁} (sY : isSheaf ℓ₀ Y) (φ : Y → hProp ℓ₁)
           (sφ : (y : Y) → isSheaf ℓ₀ ⟨ φ y ⟩)
           (unique : (y y' : Y) → ⟨ φ y ⟩ → ⟨ φ y' ⟩ → y ≡ y') where

    private
      D : hProp ℓ₁
      D = (Σ[ y ∶ Y ] ⟨ φ y ⟩) , λ u v →
            Σ≡Prop (λ z → ⟨ φ z ⟩isProp) (unique (u .fst) (v .fst) (u .snd) (v .snd))

    extract : ∥ Σ[ y ∶ Y ] ⟨ φ y ⟩ ∥♯[ ℓ₀ ] → Σ[ y ∶ Y ] ⟨ φ y ⟩
    extract t = y₀ , glueSheaf (sφ y₀) R dR
      (λ q → subst (λ z → ⟨ φ z ⟩) (sym (glueSheaf-β sY R dR pick q)) (invEq e q .snd))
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
-- Theorem 0: assuming ΩResizing, every sheaf truth value obeys the law of
-- excluded middle and double-negation elimination.

module _ {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
  open Classical (ΩResizing→Resizing Ωr)
  open Connectives {ℓ}

  internal-excluded-middle : (Q : Ω♯ ℓ) → ⟨ (Q ∨♯ ¬♯ Q) .fst ⟩
  internal-excluded-middle Q =
    map♯ (⊎-rec inl (λ nq → inr λ q → ⊥₀-rec (nq q))) (excluded-middle (Q .fst))

  internal-double-negation : (Q : Ω♯ ℓ) → ⟨ (¬♯ ¬♯ Q ⇒♯ Q) .fst ⟩
  internal-double-negation Q nnq =
    sheaf→stable (Q .fst) (Q .snd) λ nq → ⊥*-rec (nnq λ q → lift (nq q))
