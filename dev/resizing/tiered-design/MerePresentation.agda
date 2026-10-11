{-# OPTIONS --cubical --safe --guardedness #-}
-- Tier T₀ probe, no assumption.
-- (1) Every element of V♯ is merely presented: isPresented is a null
--     proposition, so elimProp settles it.
-- (2) "A has an ℓ-small code" is a null proposition for null A.
-- (3) Hence every Δ₀ formula of the book's syntax has an ℓ-small truth value
--     with no resizing: bounded quantifiers are read through a mere
--     presentation, which suffices because the goal is null.  Compare
--     Delta0Small, which used the real presentations of isEssSmall Ω₀.
-- (4) Δ₀-Separation in the book's record form is therefore in T₀.

open import Base.Prelude

module MerePresentation {ℓ : Level} where

open import Base.Impredicativity using ( hasSize )
open import Base.DoubleNegationSheaf
  using ( isDense; isNull; Ω♯; ⟨_⟩♯; hProp♯≡; ∥_∥♯[_]; ∥_∥♯ₚ[_]; ∣_∣♯; rec♯; map♯
        ; null∥∥♯; null¬; module Connectives )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Term; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∀̇∈; ∃̇∈ )
open import FOL.LevyHierarchy using ( Δ₀; δ-∈; δ-≐; δ-∧; δ-∨; δ-⇒; δ-⊥; δ-∀∈; δ-∃∈ )
import FOL.Semantics
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; sett; glue; glue-β; _∈_; 𝒮ᵥ; extensionalV; elimProp )
open import LocallySmall {ℓ} using ( Ω₀; locallySmall; ∈-small; isProp∈ )
open import SameLevel {ℓ} using ( ¬¬→∥∥♯₀; ∥∥♯≃¬¬ )
open import Separation0 {ℓ} using ( separate; separate→; separate← )
open import Cubical.Foundations.Equiv using ( fiber; propBiimpl→Equiv; equivΠCod )
open import Cubical.Foundations.HLevels using ( isOfHLevel≃ )

open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
open FOL.Semantics 𝒮ᵥ (sheafTruth V♯) using ( module At )
open At S id using ( _⊨_; ⟦_⟧ )
module Model = FOL.ZFModel 𝒮ᵥ
open Model using ( SetOf; setOf-unique )

------------------------------------------------------------------------
-- (1) mere presentations

Presentation : V♯ → Type (ℓ-suc ℓ)
Presentation v = Σ[ X ∶ Type ℓ ] Σ[ ix ∶ (X → V♯) ] (sett X ix ≡ v)

isPresented : V♯ → hProp (ℓ-suc ℓ)
isPresented v = ∥ Presentation v ∥♯ₚ[ ℓ ]

presented : (v : V♯) → ⟨ isPresented v ⟩
presented = elimProp (λ v → isPresented v .snd)
  (λ X ix _ → ∣ X , ix , refl ∣♯)
  (λ P d h ih → null∥∥♯ _ P d λ p →
     subst (λ v → ⟨ isPresented v ⟩) (sym (glue-β P d h p)) (ih p))

------------------------------------------------------------------------
-- (2) smallness of a null proposition is a null proposition

Small : (A : hProp (ℓ-suc ℓ)) → hProp (ℓ-suc ℓ)
Small A = hasSize ℓ A , λ (Q , e) (Q' , e') →
  Σ≡Prop (λ Q → isOfHLevel≃ 1 ⟨ A ⟩isProp ⟨ Q ⟩isProp)
         (⇔toPath (λ q → equivFun e' (invEq e q)) (λ q' → equivFun e (invEq e' q')))

nullSmall : (A : hProp (ℓ-suc ℓ)) → isNull ℓ A → isNull ℓ (Small A)
nullSmall A nA P d f = (∀[ p ∶ ⟨ P ⟩ ] f p .fst)
  , propBiimpl→Equiv ⟨ A ⟩isProp (isPropΠ λ p → ⟨ f p .fst ⟩isProp)
      (λ a p → equivFun (f p .snd) a)
      (λ k → nA P d λ p → invEq (f p .snd) (k p))

small : (A : Ω♯ ℓ) (Q : hProp ℓ) → (⟨ A ⟩♯ → ⟨ Q ⟩) → (⟨ Q ⟩ → ⟨ A ⟩♯) → hasSize ℓ (A .fst)
small A Q f g = Q , propBiimpl→Equiv ⟨ A .fst ⟩isProp ⟨ Q ⟩isProp f g

------------------------------------------------------------------------
-- (3) Δ₀ truth values are small, with no assumption

-- bounded quantifiers over a presented set, given small codes for the body
module Bounded (v : V♯) (X : Type ℓ) (ix : X → V♯) (pv : sett X ix ≡ v)
               (B : S → Ω♯ ℓ) (Q : (x : S) → hasSize ℓ (B x .fst)) where

  mem : (x : X) → ix x ∈ᵗ v
  mem x = subst (ix x ∈ᵗ_) pv ∣ x , refl ∣♯

  out : (z : S) → z ∈ᵗ v → ∥ fiber ix z ∥♯[ ℓ ]
  out z m = subst (z ∈ᵗ_) (sym pv) m

  all-small : hasSize ℓ ((∀̃[ z ∶ S ] (z ∈ v) ⇒̃ B z) .fst)
  all-small = small (∀̃[ z ∶ S ] (z ∈ v) ⇒̃ B z) (∀[ x ∶ X ] Q (ix x) .fst)
    (λ H x → equivFun (Q (ix x) .snd) (H (ix x) (mem x)))
    (λ K z m → rec♯ (B z .fst) (B z .snd)
        (λ u → subst (λ z → ⟨ B z ⟩♯) (u .snd) (invEq (Q (ix (u .fst)) .snd) (K (u .fst))))
        (out z m))

  some-small : hasSize ℓ ((∃̃[ z ∶ S ] (z ∈ v) ∧̃ B z) .fst)
  some-small = small (∃̃[ z ∶ S ] (z ∈ v) ∧̃ B z) (¬ ¬ W)
    (rec♯ (¬ ¬ W) (null¬ ℓ (¬ W)) λ u k →
       rec♯ (⊥₀ , isProp⊥) (λ P d f → d f)
         (λ w → k ∣ w .fst , equivFun (Q (ix (w .fst)) .snd)
                     (subst (λ z → ⟨ B z ⟩♯) (sym (w .snd)) (u .snd .snd)) ∣₁)
         (out (u .fst) (u .snd .fst)))
    (λ nn → map♯ (λ w → ix (w .fst) , mem (w .fst) , invEq (Q (ix (w .fst)) .snd) (w .snd))
                 (¬¬→∥∥♯₀ nn))
    where
    W : hProp ℓ
    W = ∃[ x ∶ X ] Q (ix x) .fst

Δ₀-small : ∀ {n} {φ : Formula S n} → Δ₀ φ → (γ : Vec S n) → hasSize ℓ ((γ ⊨ φ) .fst)
Δ₀-small (δ-∈ {t = t} {u}) γ = ∈-small (⟦ t ⟧ γ) (⟦ u ⟧ γ)
Δ₀-small (δ-≐ {t = t} {u}) γ = locallySmall (⟦ t ⟧ γ) (⟦ u ⟧ γ)
Δ₀-small (δ-∧ {φ = φ} {ψ} dφ dψ) γ = small ((γ ⊨ φ) ∧̃ (γ ⊨ ψ)) (Qφ .fst ∧ Qψ .fst)
  (λ h → equivFun (Qφ .snd) (h .fst) , equivFun (Qψ .snd) (h .snd))
  (λ q → invEq (Qφ .snd) (q .fst) , invEq (Qψ .snd) (q .snd))
  where
  Qφ = Δ₀-small dφ γ
  Qψ = Δ₀-small dψ γ
Δ₀-small (δ-∨ {φ = φ} {ψ} dφ dψ) γ = small ((γ ⊨ φ) ∨̃ (γ ⊨ ψ)) (¬ ¬ (Qφ .fst ∨ Qψ .fst))
  (λ h → equivFun (∥∥♯≃¬¬ _) (map♯ (⊎-rec (λ a → inl (equivFun (Qφ .snd) a)) (λ b → inr (equivFun (Qψ .snd) b))) h))
  (λ nn → map♯ (⊎-rec (λ a → inl (invEq (Qφ .snd) a)) (λ b → inr (invEq (Qψ .snd) b)))
               (invEq (∥∥♯≃¬¬ _) nn))
  where
  Qφ = Δ₀-small dφ γ
  Qψ = Δ₀-small dψ γ
Δ₀-small (δ-⇒ {φ = φ} {ψ} dφ dψ) γ = small ((γ ⊨ φ) ⇒̃ (γ ⊨ ψ)) (Qφ .fst ⇒ Qψ .fst)
  (λ h q → equivFun (Qψ .snd) (h (invEq (Qφ .snd) q)))
  (λ k a → invEq (Qψ .snd) (k (equivFun (Qφ .snd) a)))
  where
  Qφ = Δ₀-small dφ γ
  Qψ = Δ₀-small dψ γ
Δ₀-small δ-⊥ γ = small ⊥̃ ⊥ (λ b → ⊥*-rec b) (λ b → ⊥*-rec b)
Δ₀-small (δ-∀∈ {t = t} {φ} dφ) γ =
  rec♯ (Small ((γ ⊨ ∀̇∈ t φ) .fst)) (nullSmall ((γ ⊨ ∀̇∈ t φ) .fst) ((γ ⊨ ∀̇∈ t φ) .snd))
    (λ pr → Bounded.all-small (⟦ t ⟧ γ) (pr .fst) (pr .snd .fst) (pr .snd .snd)
              (λ x → (x ∷ γ) ⊨ φ) (λ x → Δ₀-small dφ (x ∷ γ)))
    (presented (⟦ t ⟧ γ))
Δ₀-small (δ-∃∈ {t = t} {φ} dφ) γ =
  rec♯ (Small ((γ ⊨ ∃̇∈ t φ) .fst)) (nullSmall ((γ ⊨ ∃̇∈ t φ) .fst) ((γ ⊨ ∃̇∈ t φ) .snd))
    (λ pr → Bounded.some-small (⟦ t ⟧ γ) (pr .fst) (pr .snd .fst) (pr .snd .snd)
              (λ x → (x ∷ γ) ⊨ φ) (λ x → Δ₀-small dφ (x ∷ γ)))
    (presented (⟦ t ⟧ γ))

------------------------------------------------------------------------
-- (4) Δ₀-Separation in the book's record form, tier T₀

realize : (Q : S → Ω♯ ℓ) (b : S)
        → ((x : S) → x ∈ᵗ b → ⟨ Q x ⟩♯) → ((x : S) → ⟨ Q x ⟩♯ → x ∈ᵗ b)
        → isContr (SetOf Q)
realize Q b to from = setOf-unique extensionalV Q (b , λ x → hProp♯≡ (to x) (from x))

separationΔ₀ : (a : S) (φ : Formula S 1) → Δ₀ φ
             → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))
separationΔ₀ a φ dφ = realize _ (separate Q a)
  (λ x m → separate→ Q x a m .fst , invEq (Δ₀-small dφ (x ∷ []) .snd) (separate→ Q x a m .snd))
  (λ x h → separate← Q x a (h .fst) (equivFun (Δ₀-small dφ (x ∷ []) .snd) (h .snd)))
  where
  Q : S → Ω₀
  Q x = Δ₀-small dφ (x ∷ []) .fst
      , λ P d f → equivFun (Δ₀-small dφ (x ∷ []) .snd)
                    (((x ∷ []) ⊨ φ) .snd P d λ p → invEq (Δ₀-small dφ (x ∷ []) .snd) (f p))
