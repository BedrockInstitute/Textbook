{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.OrdinalSubsetCases {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.OrdinaryOrdinals

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module Ordinals = Forcing.OrdinaryOrdinals.FromZFC 𝒮 model lem using ( proper-subset-member )

  subset-cases : (x y : S) → ⟨ Ordinal x ⟩ → ⟨ Ordinal y ⟩ → ⟨ x ⊆ˢ y ⟩
    → ⟨ (x ≈ˢ y) ⊔ (x ∈ˢ y) ⟩
  subset-cases x y ordinalX ordinalY subset with lem (x ≈ˢ y)
  ... | yes equal = ∣ inl equal ∣₁
  ... | no different = ∣ inr (Ordinals.proper-subset-member x y ordinalX ordinalY subset
    (λ equal → lift (different equal))) ∣₁
