{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.NameFamilies {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; Term; con; var; _∈̇_; _∧̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( instantiate; instantiate-reading; Fits )
open import Forcing.Names 𝒮 using ( Name; Support; SupportEntry; supportAt )
open import Forcing.Collection 𝒮 using ( HasCollection )
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

private
  supportParameters : ∀ {n} → S → Fin n → Fin 2 → Term S n
  supportParameters B A zero = var A
  supportParameters B A (suc zero) = con B

  support-fits : ∀ {n} (B : S) (A : Fin n) (γ : Vec S n)
    → Fits (supportParameters B A) γ (lookup A γ ∷ B ∷ [])
  support-fits B A γ zero = refl
  support-fits B A γ (suc zero) = refl

supportFormula : ∀ {n} → S → Fin n → Formula S n
supportFormula B A = instantiate (supportParameters B A) (supportAt (suc zero) zero)

support-formula-reading : ∀ {n} (B : S) (A : Fin n) (γ : Vec S n)
  → (γ ⊨ supportFormula B A) ≡ Support B (lookup A γ)
support-formula-reading B A γ = instantiate-reading (supportParameters B A)
  (supportAt (suc zero) zero) γ (lookup A γ ∷ B ∷ []) (support-fits B A γ)

familyFormula : S → Formula S 2
familyFormula B = (var (suc zero) ∈̇ var zero) ∧̇ supportFormula B zero

family-formula-reading : (B A t : S)
  → ((A ∷ t ∷ []) ⊨ familyFormula B) ≡ ((t ∈ˢ A) ∧̃ Support B A)
family-formula-reading B A t = cong ((t ∈ˢ A) ∧̃_)
  (support-formula-reading B zero (A ∷ t ∷ []))

FamilySupport : S → S → Ω♯ (ℓ-suc ℓ)
FamilySupport B D = ∃̄[ A ∶ S ] (D ⊆ˢ A) ∧̃ Support B A

module WithOperations
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (collect : HasCollection) where

  family-support : (B D : S) → ((t : S) → ⟨ t ∈ˢ D ⟩♯ → ⟨ Name B t ⟩♯)
    → ⟨ FamilySupport B D ⟩♯
  family-support B D names = rec¬¬ (FamilySupport B D) build
    (collect D (familyFormula B) (λ t ht → map¬¬
      (λ { (A , hA) → A , subst ⟨_⟩♯ (sym (family-formula-reading B A t)) hA })
      (names t ht)))
    where
    build : Σ[ E ∶ S ] ((t : S) → ⟨ t ∈ˢ D ⟩♯
      → ⟨ ∃̄[ A ∶ S ] (A ∈ˢ E) ∧̃ ((A ∷ t ∷ []) ⊨ familyFormula B) ⟩♯)
      → ⟨ FamilySupport B D ⟩♯
    build (E , collected) = ∣ A , bounded , supported ∣¬¬
      where
      F = ℩ (separate E (supportFormula B zero))
      A = ℩ (unite F)

      member-F : (X : S) → (X ∈ˢ F) ≡ ((X ∈ˢ E) ∧̃ Support B X)
      member-F X = ℩-spec (separate E (supportFormula B zero)) X
        ∙ cong ((X ∈ˢ E) ∧̃_) (support-formula-reading B zero (X ∷ []))

      member-A : (x : S) → (x ∈ˢ A) ≡ (∃̄[ X ∶ S ] (X ∈ˢ F) ∧̃ (x ∈ˢ X))
      member-A = ℩-spec (unite F)

      bounded : ⟨ D ⊆ˢ A ⟩♯
      bounded t ht = subst ⟨_⟩♯ (sym (member-A t))
        (map¬¬ (λ { (X , hX , body) →
          let evidence = subst ⟨_⟩♯ (family-formula-reading B X t) body
          in X , subst ⟨_⟩♯ (sym (member-F X)) (hX , snd evidence) , fst evidence })
          (collected t ht))

      supported : ⟨ Support B A ⟩♯
      supported t ht q hq = rec¬¬ (SupportEntry B A q)
        (λ { (X , hX , htX) → map¬¬
          (λ { (a , hb) → a , map¬¬
            (λ { (b , pair , ha , hb) → b , pair ,
              subst ⟨_⟩♯ (sym (member-A a)) ∣ X , hX , ha ∣¬¬ , hb }) hb })
          (snd (subst ⟨_⟩♯ (member-F X) hX) t htX q hq) })
        (subst ⟨_⟩♯ (member-A t) ht)
