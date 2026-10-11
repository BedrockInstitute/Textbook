{-# OPTIONS --cubical --safe --guardedness #-}
-- The lifting theorems for V♯ in the shape the design proposes.
--   tier T₀ : V⊨ZF₀                       (no assumption, V0Model)
--   tier T₁ : isEssSmall Ω₀  ⊢ Union, Power                   (ZFLift₁)
--   tier T₁': NR             ⊢ full Separation                (NRSeparation)
--   tier T₂ : ΩResizing♯ = both, hence isZFModel
-- The full theorem is literally `assemble V⊨ZF₀ (liftV r)`: the book's
-- isZFModel record and the statement `V⊨ZF : ΩResizing … → isZFModel` keep
-- their shape, only the proof is restructured.

open import Base.Prelude

module V1Lift {ℓ : Level} where

open import Base.Impredicativity using ( ΩResizing )
open import Base.DoubleNegationSheaf using ( isNull; Ω♯; ⟨_⟩♯; hProp♯≡; module Connectives )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula )
import FOL.Semantics
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ; extensionalV )
open import LocallySmall {ℓ} using ( Ω₀ )
open import BoolSheaf {ℓ} using ( isEssSmall )
open import InternalResizing {ℓ} using ( NR )
open import SharpResizing {ℓ} using ( ΩResizing♯; Ωr→Ω♯r; Ω♯r→NR; Ω♯r→essSmallΩ₀ )
open import ZF0Model 𝒮ᵥ using ( isZF₀Model; ZFLift; assemble )
open import V0Model {ℓ} using ( V⊨ZF₀; realize )
open import NRSeparation {ℓ} using ( separationNR )

open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
module Model = FOL.ZFModel 𝒮ᵥ
open Model using ( SetOf; isZFModel; _⊆ˢ_ )
open FOL.Semantics 𝒮ᵥ (sheafTruth V♯) using ( module At )
open At S id using ( _⊨_ )

-- tier T₁: what Ω¬¬-resizing alone adds
record ZFLift₁ : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    hasUnion        : (a : S) → isContr (SetOf (λ x → ∃̃[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y)))
    hasPower        : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))

module T₁ (Ω₀r : isEssSmall Ω₀) where
  open import SharpConstructions {ℓ} Ω₀r using ( ⋃_; ⋃→; ⋃←; 𝒫V; power→; power← )

  lift₁ : ZFLift₁
  lift₁ = record
    { hasUnion = λ a → realize _ (⋃ a) (λ x → ⋃→) (λ x → ⋃←)
    ; hasPower = λ a → realize _ (𝒫V a) (λ x → power→) (λ x → power←) }

  -- tier T₂: null resizing adds Separation for every formula (NRSeparation,
  -- which does not use Ω₀r at all)
  module T₂ (nr : NR) where
    lift₂ : ZFLift V⊨ZF₀
    lift₂ = record
      { hasUnion      = ZFLift₁.hasUnion lift₁
      ; hasSeparation = separationNR nr
      ; hasPower      = ZFLift₁.hasPower lift₁ }

liftV : ΩResizing♯ → ZFLift V⊨ZF₀
liftV r = T₁.T₂.lift₂ (Ω♯r→essSmallΩ₀ r) (Ω♯r→NR r)

V⊨ZF♯ : ΩResizing♯ → isZFModel
V⊨ZF♯ r = assemble V⊨ZF₀ (liftV r)

V⊨ZF : ΩResizing (ℓ-suc ℓ) ℓ → isZFModel
V⊨ZF Ωr = V⊨ZF♯ (Ωr→Ω♯r Ωr)
