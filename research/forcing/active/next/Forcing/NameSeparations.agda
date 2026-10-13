{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.NameSeparations {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; Term; con; var; _∧̇_; ∃̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; binary; binary-reading; instantiate; instantiate-reading; Fits )
open import Forcing.AtomicSyntax 𝒮 using ( Below; belowAt )
open import Forcing.Names 𝒮 using ( Name; Support )
open import Forcing.Products 𝒮 using ( Product )
import Forcing.NameConstruction
import Forcing.FormulaCode
open import Forcing.Stable using ( _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Source : (B R z t a p : S) → Ω♯ (ℓ-suc ℓ)
Source B R z t a p = ∃̄[ b ∶ S ] Entry a b t ∧̃ Below B R z p b

sourceAt : ∀ {n} → (B R z t a p : Fin n) → Formula S n
sourceAt B R z t a p = ∃̇ (entryAt (suc a) zero (suc t)
  ∧̇ belowAt (suc B) (suc R) (suc z) (suc p) zero)

private
  i₀ i₁ i₂ i₃ i₄ i₅ : Fin 6
  i₀ = zero
  i₁ = suc zero
  i₂ = suc (suc zero)
  i₃ = suc (suc (suc zero))
  i₄ = suc (suc (suc (suc zero)))
  i₅ = suc (suc (suc (suc (suc zero))))

sourceFormula : (B R z t : S) → Formula S 2
sourceFormula B R z t = binary (sourceAt i₅ i₄ i₃ i₂ i₁ i₀) (t ∷ z ∷ R ∷ B ∷ [])

source-reading : (B R z t a p : S)
  → ((p ∷ a ∷ []) ⊨ sourceFormula B R z t) ≡ Source B R z t a p
source-reading B R z t a p = binary-reading (sourceAt i₅ i₄ i₃ i₂ i₁ i₀)
  (t ∷ z ∷ R ∷ B ∷ []) p a

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Construction = Forcing.NameConstruction.WithOperations 𝒮 reflect realize pairing separate unite power using ( comprehend; entry-reading; member-product; name-comprehension )

  module AtParameters (B R z : S) where

    module WithConstants {κ} (K : Type κ) (ι : K → S) where

      private module Compiled = Forcing.FormulaCode.Parameters.WithConstants 𝒮 B R z K ι using ( Forces; forceCode; code-reading )

      private
        forceParameters : ∀ {n} → Vec S n → Fin (5 + n) → Term S 2
        forceParameters γ zero = var zero
        forceParameters γ (suc zero) = con z
        forceParameters γ (suc (suc zero)) = con R
        forceParameters γ (suc (suc (suc zero))) = con B
        forceParameters γ (suc (suc (suc (suc zero)))) = var (suc zero)
        forceParameters γ (suc (suc (suc (suc (suc i))))) = con (lookup i γ)

        force-fits : ∀ {n} (γ : Vec S n) (a p : S)
          → Fits (forceParameters γ) (p ∷ a ∷ []) (p ∷ z ∷ R ∷ B ∷ a ∷ γ)
        force-fits γ a p zero = refl
        force-fits γ a p (suc zero) = refl
        force-fits γ a p (suc (suc zero)) = refl
        force-fits γ a p (suc (suc (suc zero))) = refl
        force-fits γ a p (suc (suc (suc (suc zero)))) = refl
        force-fits γ a p (suc (suc (suc (suc (suc i))))) = refl

      bodyFormula : ∀ {n} → Formula K (suc n) → Vec S n → Formula S 2
      bodyFormula φ γ = instantiate (forceParameters γ) (Compiled.forceCode φ)

      opaque
       unfolding Compiled.Forces
       body-reading : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) (a p : S)
         → ((p ∷ a ∷ []) ⊨ bodyFormula φ γ) ≡ Compiled.Forces φ (a ∷ γ) p
       body-reading φ γ a p = instantiate-reading (forceParameters γ) (Compiled.forceCode φ)
         (p ∷ a ∷ []) (p ∷ z ∷ R ∷ B ∷ a ∷ γ) (force-fits γ a p) ∙ Compiled.code-reading φ (a ∷ γ) p

      separationFormula : ∀ {n} → S → Formula K (suc n) → Vec S n → Formula S 2
      separationFormula t φ γ = sourceFormula B R z t ∧̇ bodyFormula φ γ

      separation-reading : ∀ {n} (t : S) (φ : Formula K (suc n)) (γ : Vec S n) (a p : S)
        → ((p ∷ a ∷ []) ⊨ separationFormula t φ γ)
          ≡ (Source B R z t a p ∧̃ Compiled.Forces φ (a ∷ γ) p)
      separation-reading t φ γ a p = cong₂ _∧̃_
        (source-reading B R z t a p) (body-reading φ γ a p)

      separationRoot : ∀ {n} → (A t : S) → Formula K (suc n) → Vec S n → S
      separationRoot A t φ γ = Construction.comprehend A B (separationFormula t φ γ)

      separation-root-name : ∀ {n} (A t : S) (φ : Formula K (suc n)) (γ : Vec S n)
        → ⟨ Support B A ⟩♯ → ⟨ Name B (separationRoot A t φ γ) ⟩♯
      separation-root-name A t φ γ = Construction.name-comprehension A B (separationFormula t φ γ)

      separation-root-bound : ∀ {n} (A t : S) (φ : Formula K (suc n)) (γ : Vec S n) (q : S)
        → ⟨ q ∈ˢ separationRoot A t φ γ ⟩♯ → ⟨ Product A B q ⟩♯
      separation-root-bound A t φ γ = Construction.member-product A B (separationFormula t φ γ)

      separation-root-entry : ∀ {n} (A t : S) (φ : Formula K (suc n)) (γ : Vec S n) (a p : S)
        → Entry a p (separationRoot A t φ γ)
          ≡ ((a ∈ˢ A) ∧̃ ((p ∈ˢ B) ∧̃ (Source B R z t a p ∧̃ Compiled.Forces φ (a ∷ γ) p)))
      separation-root-entry A t φ γ a p = Construction.entry-reading A B (separationFormula t φ γ) a p
        ∙ cong ((a ∈ˢ A) ∧̃_) (cong ((p ∈ˢ B) ∧̃_) (separation-reading t φ γ a p))
