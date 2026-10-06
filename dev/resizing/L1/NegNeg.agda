{-# OPTIONS --cubical --safe #-}
-- Acceptance instance 1: the Ω¬¬ semantics of V𝔅 as a hyperdoctrine.
-- Truth values are the null propositions TV ℓ; ∨ and ∃ are the sheaf
-- disjunction and existential.  The hyperdoctrine is Boolean under
-- ΩResizing, which enters only as a module parameter.
module L1.NegNeg where

open import Cubical.Foundations.Prelude hiding (_∧_; _∨_)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma using (Σ-syntax; _,_; fst; snd)
open import Cubical.Data.FinData using (Fin; zero; suc)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Vec using (Vec; _∷_)
open import Cubical.Data.Empty as ⊥₀ using ()

open import Null
open import VB
open import VBExt
open import Resizing
open import Logic
import Semantics as S𝔅

open import FOL.Syntax
  using ( Term; con; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import L1.Hyperdoctrine
open import L1.Semantic

module _ {ℓ : Level} where
  private V = V𝔅 ℓ

  -- Null truth values over any carrier at level ℓ+1 (V𝔅, or a subclass of it).
  truthValuesOn : (S : Type (ℓ-suc ℓ)) → TruthValues S (ℓ-suc (ℓ-suc ℓ)) (ℓ-suc ℓ)
  truthValuesOn S = record
    { Ω = TV ℓ ; isSetΩ = isSetNProp ℓ (ℓ-suc ℓ)
    ; T = T ; isPropT = isPropT ; Ω-ext = TV≡
    ; ⊤ᵗ = ⊥ᶜ ⇒ᶜ ⊥ᶜ ; ⊥ᵗ = ⊥ᶜ
    ; _∧ᵗ_ = _∧ᶜ_ ; _∨ᵗ_ = _∨ᶜ_ ; _⇒ᵗ_ = _⇒ᶜ_
    ; ⊤-in = λ x → x
    ; ⊥-out = lower
    ; ∧-in = _,_ ; ∧-out₁ = fst ; ∧-out₂ = snd
    ; ∨-in₁ = λ a → ∣ inl a ∣ᶜ ; ∨-in₂ = λ b → ∣ inr b ∣ᶜ
    ; ∨-out = λ {c = c} f g → recᶜ (fst c) (snd c) λ { (inl a) → f a ; (inr b) → g b }
    ; ⇒-in = λ f → f ; ⇒-out = λ f → f
    ; ∃ᵗ = ∃ᶜ ; ∀ᵗ = ∀ᶜ
    ; ∃-in = λ x fx → ∣ x , fx ∣ᶜ
    ; ∃-out = λ {c = c} f → recᶜ (fst c) (snd c) λ (x , fx) → f x fx
    ; ∀-in = λ f → f ; ∀-out = λ f → f
    }

  truthValues : TruthValues V (ℓ-suc (ℓ-suc ℓ)) (ℓ-suc ℓ)
  truthValues = truthValuesOn V

  module Sem = Semantic truthValues (λ (x : V) → x) _∈_ _≈ᶜ_

  -- The Ω¬¬ hyperdoctrine, with constants from V𝔅 itself.
  H¬¬ : Hyperdoctrine V (ℓ-suc (ℓ-suc ℓ)) (ℓ-suc ℓ)
  H¬¬ = Sem.hyperdoctrine

  -- Its interpretation is the semantics used for V𝔅 ⊨ ZF.
  agrees : {n : _} (φ : Formula V n) (γ : Vec V n) → Sem.⟦ φ ⟧ (Sem.look γ) ≡ (γ S𝔅.⊨ φ)
  agrees φ γ = Sem.agree φ γ ∙ native φ γ
    where
    tm : {n : _} (t : Term V n) (γ : Vec V n) → Sem.⟦ t ⟧ᵥ γ ≡ S𝔅.⟦ t ⟧ γ
    tm (con c) γ = refl
    tm (var i) γ = refl
    native : {n : _} (φ : Formula V n) (γ : Vec V n) → (γ Sem.⊨ᵥ φ) ≡ (γ S𝔅.⊨ φ)
    native (t ∈̇ u) γ = cong₂ _∈_ (tm t γ) (tm u γ)
    native (t ≐ u) γ = cong₂ _≈ᶜ_ (tm t γ) (tm u γ)
    native (φ ∧̇ ψ) γ = cong₂ _∧ᶜ_ (native φ γ) (native ψ γ)
    native (φ ∨̇ ψ) γ = cong₂ _∨ᶜ_ (native φ γ) (native ψ γ)
    native (φ ⇒̇ ψ) γ = cong₂ _⇒ᶜ_ (native φ γ) (native ψ γ)
    native ⊥̇ γ = refl
    native (∃̇ φ) γ = cong ∃ᶜ (funExt λ x → native φ (x ∷ γ))
    native (∀̇ φ) γ = cong ∀ᶜ (funExt λ x → native φ (x ∷ γ))
    native (∀̇∈ t φ) γ = cong ∀ᶜ (funExt λ x → cong₂ _⇒ᶜ_ (cong (x ∈_) (tm t γ)) (native φ (x ∷ γ)))
    native (∃̇∈ t φ) γ = cong ∃ᶜ (funExt λ x → cong₂ _∧ᶜ_ (cong (x ∈_) (tm t γ)) (native φ (x ∷ γ)))

  module Classical (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
    open Codes Ωr using (rsz)
    open WithResizing rsz using (¬¬→∥∥ᶜ)

    classicalOn : (S : Type (ℓ-suc ℓ)) → TruthValues.isClassical (truthValuesOn S)
    classicalOn S a = ¬¬→∥∥ᶜ λ k → k (inr λ x → ⊥₀.rec (k (inl x)))

    classical : TruthValues.isClassical truthValues
    classical = classicalOn V

    H¬¬-boolean : Hyperdoctrine.isBoolean H¬¬
    H¬¬-boolean = Sem.boolean classical

    -- Elementarity transfer between subclasses of V𝔅 without LEM: the
    -- Ω¬¬ counterpart of SatTransfer.  Only ΩResizing makes the fibres Boolean.
    module SubclassTransfer (MA MB : V → TV ℓ) where
      SA SB : Type (ℓ-suc ℓ)
      SA = Σ[ x ∈ V ] T (MA x)
      SB = Σ[ x ∈ V ] T (MB x)

      module Along (g : SA → SB)
        (at∈ : (a b : SA) → (fst a ∈ fst b) ≡ (fst (g a) ∈ fst (g b)))
        (at≐ : (a b : SA) → (fst a ≈ᶜ fst b) ≡ (fst (g a) ≈ᶜ fst (g b))) where

        module SA' = Semantic (truthValuesOn SA) (λ (a : SA) → a) (λ a b → fst a ∈ fst b) (λ a b → fst a ≈ᶜ fst b)
        module SB' = Semantic (truthValuesOn SB) g (λ a b → fst a ∈ fst b) (λ a b → fst a ≈ᶜ fst b)

        pull : Morphism SB'.hyperdoctrine SA'.hyperdoctrine
        pull = record
          { f = λ p δ → p (λ i → g (δ i))
          ; f-[] = λ a σ → funExt λ δ → cong a (funExt λ i → tm-g (σ i) δ)
          ; f-⊤ = refl ; f-⊥ = refl
          ; f-∧ = λ a b → refl ; f-∨ = λ a b → refl ; f-⇒ = λ a b → refl
          ; f-mem = funExt λ ρ → sym (at∈ (ρ zero) (ρ (suc zero)))
          ; f-eq = funExt λ ρ → sym (at≐ (ρ zero) (ρ (suc zero)))
          }
          where tm-g : ∀ {n} (t : Term SA n) (δ : Fin n → SA) → SB'.⟦ t ⟧ₜ (λ i → g (δ i)) ≡ g (SA'.⟦ t ⟧ₜ δ)
                tm-g (con c) δ = refl
                tm-g (var i) δ = refl

        open Morphism pull public using ( TarskiVaught; module Elementary )

        elementary : TarskiVaught → ∀ {n} (φ : Formula SA n) → Morphism.f pull (SB'.⟦ φ ⟧) ≡ SA'.⟦ φ ⟧
        elementary tv = Elementary.elementary
          (SB'.boolean (classicalOn SB)) (SA'.boolean (classicalOn SA)) tv
