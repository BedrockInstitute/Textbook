{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CoverBounds {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import FOL.Manipulation.Relabelling using ( ⊨-map )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Choice 𝒮 using ( HasChoice )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE )
open import Forcing.Products 𝒮 using ( Product )
open import Forcing.Fibers 𝒮 using ( Fiber; FiberWithConstants; fiber-constant-reading )
import Forcing.AxiomSyntax
import Forcing.SetFunctions
import Forcing.Fibers
import Forcing.SurjectionBounds
import Forcing.UnionBounds
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) (choice : HasChoice) where

  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models describes using ( compose )
  private module Fibers = Forcing.Fibers.FromTheory 𝒮 reflect realize models describes using ( module Family )
  private module Surjections = Forcing.SurjectionBounds.FromTheory 𝒮 reflect realize models describes choice using ( range-bound )
  private module Unions = Forcing.UnionBounds.FromTheory 𝒮 reflect realize models describes choice using ( cartesian; cartesian-reading; union-bound )
  open Unions public using ( cartesian; cartesian-reading )

  module AtCover (J X κ μ : S) (φ : Formula S 2)
    (indexed : ⟨ CardinalLE J κ ⟩♯)
    (small : (i : S) → ⟨ i ∈ˢ J ⟩♯ → (D : S) → ⟨ Fiber φ X i D ⟩♯ → ⟨ CardinalLE D μ ⟩♯)
    (covered : (x : S) → ⟨ x ∈ˢ X ⟩♯ → ⟨ ∃̄[ i ∶ S ] (i ∈ˢ J) ∧̃ ((i ∷ x ∷ []) ⊨ φ) ⟩♯) where

    module FibersOf = Fibers.Family J X φ using ( family-reading; fiber; fiber-law; fiber-reading; function; graph; power; family )
    family : S
    family = FibersOf.family

    family-indexed : ⟨ CardinalLE family κ ⟩♯
    family-indexed = rec¬¬ (CardinalLE family κ)
      (λ { (F , first) → rec¬¬ (CardinalLE family κ)
        (λ { (G , second) → Functions.compose family J κ F G first second }) indexed })
      (Surjections.range-bound J FibersOf.power FibersOf.graph FibersOf.function)

    family-small : (D : S) → ⟨ D ∈ˢ family ⟩♯ → ⟨ CardinalLE D μ ⟩♯
    family-small D hD = rec¬¬ (CardinalLE D μ)
      (λ { (i , hi , law) → small i hi D law }) (subst ⟨_⟩♯ (FibersOf.family-reading D) hD)

    united : (x : S) → (x ∈ˢ X) ≡ (∃̄[ D ∶ S ] (D ∈ˢ family) ∧̃ (x ∈ˢ D))
    united x = Ω♯≡ forward backward
      where
      forward : ⟨ x ∈ˢ X ⟩♯ → ⟨ ∃̄[ D ∶ S ] (D ∈ˢ family) ∧̃ (x ∈ˢ D) ⟩♯
      forward hx = map¬¬ (λ { (i , hi , body) → FibersOf.fiber i ,
        subst ⟨_⟩♯ (sym (FibersOf.family-reading (FibersOf.fiber i)))
          ∣ i , hi , FibersOf.fiber-law i ∣¬¬ ,
        subst ⟨_⟩♯ (sym (FibersOf.fiber-reading i x)) (hx , body) }) (covered x hx)

      backward : ⟨ ∃̄[ D ∶ S ] (D ∈ˢ family) ∧̃ (x ∈ˢ D) ⟩♯ → ⟨ x ∈ˢ X ⟩♯
      backward = rec¬¬ (x ∈ˢ X)
        (λ { (D , hD , hx) → rec¬¬ (x ∈ˢ X)
          (λ { (i , hi , law) → fst (fst (law x) hx) })
          (subst ⟨_⟩♯ (FibersOf.family-reading D) hD) })

    bound : (W : S) → ((q : S) → (q ∈ˢ W) ≡ Product κ μ q) → ⟨ CardinalLE X W ⟩♯
    bound W product = Unions.union-bound family X κ μ W family-indexed united family-small product

    actual-bound : ⟨ CardinalLE X (cartesian κ μ) ⟩♯
    actual-bound = bound (cartesian κ μ) (cartesian-reading κ μ)

  cover-bound : (J X κ μ W : S) (φ : Formula S 2) → ⟨ CardinalLE J κ ⟩♯
    → ((i : S) → ⟨ i ∈ˢ J ⟩♯ → (D : S) → ⟨ Fiber φ X i D ⟩♯ → ⟨ CardinalLE D μ ⟩♯)
    → ((x : S) → ⟨ x ∈ˢ X ⟩♯ → ⟨ ∃̄[ i ∶ S ] (i ∈ˢ J) ∧̃ ((i ∷ x ∷ []) ⊨ φ) ⟩♯)
    → ((q : S) → (q ∈ˢ W) ≡ Product κ μ q) → ⟨ CardinalLE X W ⟩♯
  cover-bound J X κ μ W φ indexed small covered product =
    AtCover.bound J X κ μ φ indexed small covered W product

  actual-cover-bound : (J X κ μ : S) (φ : Formula S 2) → ⟨ CardinalLE J κ ⟩♯
    → ((i : S) → ⟨ i ∈ˢ J ⟩♯ → (D : S) → ⟨ Fiber φ X i D ⟩♯ → ⟨ CardinalLE D μ ⟩♯)
    → ((x : S) → ⟨ x ∈ˢ X ⟩♯ → ⟨ ∃̄[ i ∶ S ] (i ∈ˢ J) ∧̃ ((i ∷ x ∷ []) ⊨ φ) ⟩♯)
    → ⟨ CardinalLE X (cartesian κ μ) ⟩♯
  actual-cover-bound J X κ μ φ indexed small covered = AtCover.actual-bound J X κ μ φ indexed small covered

  compressed-cover-bound : (J X κ μ C : S) (φ : Formula S 2) → ⟨ CardinalLE J κ ⟩♯
    → ((i : S) → ⟨ i ∈ˢ J ⟩♯ → (D : S) → ⟨ Fiber φ X i D ⟩♯ → ⟨ CardinalLE D μ ⟩♯)
    → ((x : S) → ⟨ x ∈ˢ X ⟩♯ → ⟨ ∃̄[ i ∶ S ] (i ∈ˢ J) ∧̃ ((i ∷ x ∷ []) ⊨ φ) ⟩♯)
    → ⟨ CardinalLE (cartesian κ μ) C ⟩♯ → ⟨ CardinalLE X C ⟩♯
  compressed-cover-bound J X κ μ C φ indexed small covered compressed = rec¬¬ (CardinalLE X C)
    (λ { (F , first) → rec¬¬ (CardinalLE X C)
      (λ { (G , second) → Functions.compose X (cartesian κ μ) C F G first second }) compressed })
    (actual-cover-bound J X κ μ φ indexed small covered)

  coverWithConstants : ∀ {κ′} {K : Type κ′} (ι : K → S) (φ : Formula K 2)
    → (J X κ μ : S) → ⟨ CardinalLE J κ ⟩♯
    → ((i : S) → ⟨ i ∈ˢ J ⟩♯ → (D : S) → ⟨ FiberWithConstants ι φ X i D ⟩♯ → ⟨ CardinalLE D μ ⟩♯)
    → ((x : S) → ⟨ x ∈ˢ X ⟩♯ → ⟨ ∃̄[ i ∶ S ] (i ∈ˢ J) ∧̃ At._⊨_ K ι (i ∷ x ∷ []) φ ⟩♯)
    → ⟨ CardinalLE X (cartesian κ μ) ⟩♯
  coverWithConstants ι φ J X κ μ indexed small covered = actual-cover-bound J X κ μ (mapFo ι φ) indexed
    (λ i hi D law → small i hi D (subst ⟨_⟩♯ (fiber-constant-reading ι φ X i D) law))
    (λ x hx → map¬¬ (λ { (i , hi , body) → i , hi ,
      subst ⟨_⟩♯ (sym (⊨-map 𝒮 (stableTruth _) ι id φ (i ∷ x ∷ []))) body }) (covered x hx))

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes (axioms Forcing.AxiomSyntax.choice) public
