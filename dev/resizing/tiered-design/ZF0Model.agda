{-# OPTIONS --cubical --safe --guardedness #-}
-- Tier T₀ record (design probe).  The resizing-free fragment of the book's
-- FOL.ZFModel.isZFModel for an arbitrary ZFStructure over the sheaf truth
-- values: Extensionality, Foundation, Empty set, Pairing, Infinity with the
-- book's numeral interface, Replacement in the book's exact form, and
-- Separation by predicates valued in Ω₀ (small ¬¬-stable propositions) and by
-- Δ₀ formulas of the book's syntax.  Union,
-- Power Set and formula Separation are not fields: they are the three fields
-- that the lifting theorem adds.  `assemble` shows that isZFModel is exactly
-- isZF₀Model plus those three fields, so the book's record is unchanged.

open import Base.Prelude using ( ℓ-suc )
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )

module ZF0Model {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ ℓ)) where

open import Base.Prelude
open import FOL.Syntax using ( Formula )
open import FOL.LevyHierarchy using ( Δ₀ )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; isNull; ∥_∥♯[_]; module Connectives )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; isZFModel; _⊆ˢ_ )
open import LocallySmall {ℓ} using ( Ω₀ )


open TruthView 𝒮 (sheafTruth _)
open Connectives {ℓ}
open At S id using ( _⊨_ )

-- an Ω₀-valued predicate, read as a sheaf truth value one level up
↑₀ : Ω₀ → Ω♯ ℓ
↑₀ (Q , n) = (Lift {ℓ} {ℓ-suc ℓ} ⟨ Q ⟩ , isOfHLevelLift 1 (Q .snd))
           , λ P d f → lift (n P d (λ p → lower (f p)))

record isZF₀Model : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    extensional    : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b
    foundation     : Sheafified.WellFounded♯ _∈ᵗ_ ℓ
    hasEmpty       : isContr (SetOf (λ _ → ⊥̃))
    hasPair        : (a b : S) → isContr (SetOf (λ x → (x ≈ˢ a) ∨̃ (x ≈ˢ b)))
    hasSeparation₀ : (a : S) (Q : S → Ω₀)
                   → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ↑₀ (Q x)))
    hasSeparationΔ₀ : (a : S) (φ : Formula S 1) → Δ₀ φ
                   → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))
    hasReplacement : (a : S) (φ : Formula S 2)
                   → ((x : S) → ⟨ x ∈ˢ a ⟩♯ → isContr (Σ[ y ∶ S ] ⟨ (y ∷ x ∷ []) ⊨ φ ⟩♯))
                   → isContr (SetOf (λ y → ∃̃[ x ∶ S ] (x ∈ˢ a) ∧̃ ((y ∷ x ∷ []) ⊨ φ)))
    numeral        : ℕ → S
    numeral-zero   : (z : S) → ⟨ z ∈ˢ numeral zero ⟩♯ → ⊥₀
    numeral-suc    : (n : ℕ) (z : S)
                   → (⟨ z ∈ˢ numeral (suc n) ⟩♯ → ⟨ (z ∈ˢ numeral n) ∨̃ (z ≈ˢ numeral n) ⟩♯)
                   × (⟨ (z ∈ˢ numeral n) ∨̃ (z ≈ˢ numeral n) ⟩♯ → ⟨ z ∈ˢ numeral (suc n) ⟩♯)
  isNumeral : S → Ω♯ ℓ
  isNumeral x = ∃̃[ n ∶ Lift {ℓ-zero} {ℓ-suc ℓ} ℕ ] x ≈ˢ numeral (lower n)
  field
    hasInfinity : isContr (SetOf isNumeral)

-- The three fields that the lifting tier supplies.
record ZFLift (zf₀ : isZF₀Model) : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    hasUnion      : (a : S) → isContr (SetOf (λ x → ∃̃[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y)))
    hasSeparation : (a : S) (φ : Formula S 1)
                  → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))
    hasPower      : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))

-- The book's record is the tier record plus the lift: no change to isZFModel.
assemble : (zf₀ : isZF₀Model) → ZFLift zf₀ → isZFModel
assemble zf₀ lf = record
  { extensional    = Z.extensional
  ; foundation     = Z.foundation
  ; hasEmpty       = Z.hasEmpty
  ; hasPair        = Z.hasPair
  ; hasUnion       = L.hasUnion
  ; hasSeparation  = L.hasSeparation
  ; hasReplacement = Z.hasReplacement
  ; hasPower       = L.hasPower
  ; numeral        = Z.numeral
  ; numeral-zero   = Z.numeral-zero
  ; numeral-suc    = Z.numeral-suc
  ; hasInfinity    = Z.hasInfinity }
  where
  module Z = isZF₀Model zf₀
  module L = ZFLift lf
