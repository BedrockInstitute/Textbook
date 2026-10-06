{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.CCCDenseBound {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.PossibleValueSyntax 𝒮 using ( Value; Collision )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.ChainCondition 𝒮 using ( CountableChainCondition )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Choice 𝒮 using ( HasChoice )
import Forcing.AxiomSyntax
import Forcing.SetFunctions
import Forcing.ConditionOrder
import Forcing.CCCPossibleCover

open hPropView 𝒮

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (models : ModelsZF) (choice : HasChoice) (lem : LEM ℓ) where

  private module Covers = Forcing.CCCPossibleCover.FromTheory 𝒮 reflect realize models choice lem using ( cartesian; module AtOrder )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models using ( restrict )
  open Covers public using ( cartesian )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; Neg; below-refl )
    private module Pools = Covers.AtOrder B R z order using ( module AtCondition )

    module AtCondition (b f p A X : S) (positive : ⟨ Positive B z p ⟩)
      (total : (y : S) → ⟨ y ∈ˢ X ⟩
        → ⟨ Conditions.Dense (λ q → ∃[ x ∶ S ] (x ∈ˢ A) ⊓ Value B R z b f q y x) p ⟩) where

      private module Pool = Pools.AtCondition b f p A X using ( bound; cover; value-member )

      abstract
        covers-all : ⟨ X ⊆ˢ Pool.cover ⟩
        covers-all y hy = rec₁ ⟨ y ∈ˢ Pool.cover ⟩isProp
          (λ { (q , below , values) → rec₁ ⟨ y ∈ˢ Pool.cover ⟩isProp
            (λ { (x , hx , value) → Pool.value-member y x q hy hx below value }) values })
          (total y hy p (Conditions.below-refl p (fst positive) (snd positive)))

        injection-bound : (μ κ : S) → ⟨ CountableChainCondition μ B R z ⟩ → ⟨ CardinalLE A κ ⟩
          → ⟨ Conditions.Neg (Collision B R z b f A X) p ⟩
          → ⟨ CardinalLE X (cartesian κ μ) ⟩
        injection-bound μ κ chain indexed absent = rec₁ ⟨ CardinalLE X (cartesian κ μ) ⟩isProp
          (λ { (F , injection) → Functions.restrict X Pool.cover (cartesian κ μ) F covers-all injection })
          (Pool.bound μ κ chain indexed (fst positive) absent)

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) (axioms Forcing.AxiomSyntax.choice) lem public
