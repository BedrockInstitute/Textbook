{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.OrdinalSubsetCases {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.OrdinaryOrdinals
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∨̄_; byCases; ∣_∣¬¬ )


open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Ordinals = Forcing.OrdinaryOrdinals.FromZFC 𝒮 model describes using ( proper-subset-member )

  subset-cases : (x y : S) → ⟨ Ordinal x ⟩♯ → ⟨ Ordinal y ⟩♯ → ⟨ x ⊆ˢ y ⟩♯
    → ⟨ (x ≈ˢ y) ∨̄ (x ∈ˢ y) ⟩♯
  subset-cases x y ordinalX ordinalY subset = byCases (x ≈ˢ y) ((x ≈ˢ y) ∨̄ (x ∈ˢ y))
    (λ equal → ∣ inl equal ∣¬¬)
    λ different → ∣ inr (Ordinals.proper-subset-member x y ordinalX ordinalY subset
      different) ∣¬¬
