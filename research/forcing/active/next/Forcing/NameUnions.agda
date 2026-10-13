{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.NameUnions {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; _∧̇_; ∃̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; binary; binary-reading )
open import Forcing.Names 𝒮 using ( Name; Support )
open import Forcing.NameSeparations 𝒮 using ( Source; sourceAt )
import Forcing.NameConstruction
open import Forcing.Stable using ( _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

UnionSource : (B R z t a p : S) → Ω♯ (ℓ-suc ℓ)
UnionSource B R z t a p = ∃̄[ s ∶ S ] Source B R z t s p ∧̃ Source B R z s a p

unionAt : ∀ {n} → (B R z t a p : Fin n) → Formula S n
unionAt B R z t a p = ∃̇ (sourceAt (suc B) (suc R) (suc z) (suc t) zero (suc p)
  ∧̇ sourceAt (suc B) (suc R) (suc z) zero (suc a) (suc p))

private
  i₀ i₁ i₂ i₃ i₄ i₅ : Fin 6
  i₀ = zero
  i₁ = suc zero
  i₂ = suc (suc zero)
  i₃ = suc (suc (suc zero))
  i₄ = suc (suc (suc (suc zero)))
  i₅ = suc (suc (suc (suc (suc zero))))

unionFormula : (B R z t : S) → Formula S 2
unionFormula B R z t = binary (unionAt i₅ i₄ i₃ i₂ i₁ i₀) (t ∷ z ∷ R ∷ B ∷ [])

union-reading : (B R z t a p : S)
  → ((p ∷ a ∷ []) ⊨ unionFormula B R z t) ≡ UnionSource B R z t a p
union-reading B R z t a p = binary-reading (unionAt i₅ i₄ i₃ i₂ i₁ i₀)
  (t ∷ z ∷ R ∷ B ∷ []) p a

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Construction = Forcing.NameConstruction.WithOperations 𝒮 reflect realize pairing separate unite power using ( comprehend; entry-reading; name-comprehension )

  unionRoot : (A B R z t : S) → S
  unionRoot A B R z t = Construction.comprehend A B (unionFormula B R z t)

  union-root-entry : (A B R z t a p : S)
    → Entry a p (unionRoot A B R z t)
      ≡ ((a ∈ˢ A) ∧̃ ((p ∈ˢ B) ∧̃ UnionSource B R z t a p))
  union-root-entry A B R z t a p = Construction.entry-reading A B (unionFormula B R z t) a p
    ∙ cong ((a ∈ˢ A) ∧̃_) (cong ((p ∈ˢ B) ∧̃_) (union-reading B R z t a p))

  union-root-name : (A B R z t : S) → ⟨ Support B A ⟩♯ → ⟨ Name B (unionRoot A B R z t) ⟩♯
  union-root-name A B R z t = Construction.name-comprehension A B (unionFormula B R z t)
