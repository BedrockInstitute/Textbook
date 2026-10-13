{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CountableBounds {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Choice 𝒮 using ( HasChoice )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE )
open import Forcing.Fibers 𝒮 using ( Fiber; FiberWithConstants )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
import Forcing.AxiomSyntax
import Forcing.OmegaProducts
import Forcing.UnionBounds
import Forcing.CoverBounds
import Forcing.SetFunctions
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) (choice : HasChoice) where

  private module Products = Forcing.OmegaProducts.FromTheory 𝒮 reflect realize models describes using ( cartesian; cartesian-reading; module OnNaturals )
  private module Unions = Forcing.UnionBounds.FromTheory 𝒮 reflect realize models describes choice using ( compressed-union-bound; union; union-reading )
  private module Covers = Forcing.CoverBounds.FromTheory 𝒮 reflect realize models describes choice using ( compressed-cover-bound; coverWithConstants )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models describes using ( compose )
  open Unions public using ( union; union-reading )
  open Products public using ( cartesian; cartesian-reading )

  module OnNaturals (ω : S) (natural : ⟨ NaturalNumbers ω ⟩♯) where

    private module Squares = Products.OnNaturals ω natural using ( countable-product-bound; finite-countable-bound; omega-square-bound )
    open Squares public using ( omega-square-bound; countable-product-bound; finite-countable-bound )

    countable-union-bound : (A : S) → ⟨ CardinalLE A ω ⟩♯
      → ((T : S) → ⟨ T ∈ˢ A ⟩♯ → ⟨ CardinalLE T ω ⟩♯) → ⟨ CardinalLE (union A) ω ⟩♯
    countable-union-bound A indexed small = Unions.compressed-union-bound A ω ω ω
      indexed small omega-square-bound

    countable-cover-bound : (J X : S) (φ : Formula S 2) → ⟨ CardinalLE J ω ⟩♯
      → ((i : S) → ⟨ i ∈ˢ J ⟩♯ → (D : S) → ⟨ Fiber φ X i D ⟩♯ → ⟨ CardinalLE D ω ⟩♯)
      → ((x : S) → ⟨ x ∈ˢ X ⟩♯ → ⟨ ∃̄[ i ∶ S ] (i ∈ˢ J) ∧̃ ((i ∷ x ∷ []) ⊨ φ) ⟩♯)
      → ⟨ CardinalLE X ω ⟩♯
    countable-cover-bound J X φ indexed small covered = Covers.compressed-cover-bound J X ω ω ω φ
      indexed small covered omega-square-bound

    module WithConstants {κ} (K : Type κ) (ι : K → S) where

      open At K ι using () renaming ( _⊨_ to _⊨ᵏ_ )

      countable-cover-with-constants : (J X : S) (φ : Formula K 2) → ⟨ CardinalLE J ω ⟩♯
        → ((i : S) → ⟨ i ∈ˢ J ⟩♯ → (D : S) → ⟨ FiberWithConstants ι φ X i D ⟩♯ → ⟨ CardinalLE D ω ⟩♯)
        → ((x : S) → ⟨ x ∈ˢ X ⟩♯ → ⟨ ∃̄[ i ∶ S ] (i ∈ˢ J) ∧̃ ((i ∷ x ∷ []) ⊨ᵏ φ) ⟩♯)
        → ⟨ CardinalLE X ω ⟩♯
      countable-cover-with-constants J X φ indexed small covered = rec¬¬ (CardinalLE X ω)
        (λ { (F , first) → rec¬¬ (CardinalLE X ω)
          (λ { (G , second) → Functions.compose X (cartesian ω ω) ω F G first second }) omega-square-bound })
        (Covers.coverWithConstants ι φ J X ω ω indexed small covered)

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes (axioms Forcing.AxiomSyntax.choice) public
