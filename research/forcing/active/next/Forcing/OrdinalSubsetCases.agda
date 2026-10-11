{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.OrdinalSubsetCases {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( isSheaf; ⟨_⟩♯; ∣_∣♯; module Connectives )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.OrdinaryOrdinals

open import Forcing.ClassicalSheaf using ( byCases♯ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}

module FromZFC (model : OrdinaryZFC) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  private module Ordinals = Forcing.OrdinaryOrdinals.FromZFC 𝒮 model sheafS nr using ( proper-subset-member )

  subset-cases : (x y : S) → ⟨ Ordinal x ⟩♯ → ⟨ Ordinal y ⟩♯ → ⟨ x ⊆ˢ y ⟩♯
    → ⟨ (x ≈ˢ y) ∨̃ (x ∈ˢ y) ⟩♯
  subset-cases x y ordinalX ordinalY subset = byCases♯ nr (x ≈ˢ y) ((x ≈ˢ y) ∨̃ (x ∈ˢ y))
    (λ equal → ∣ inl equal ∣♯)
    λ different → ∣ inr (Ordinals.proper-subset-member x y ordinalX ordinalY subset
      different) ∣♯
