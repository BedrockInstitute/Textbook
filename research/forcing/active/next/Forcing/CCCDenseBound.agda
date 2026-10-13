{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CCCDenseBound {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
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
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) (choice : HasChoice) where

  private module Covers = Forcing.CCCPossibleCover.FromTheory 𝒮 reflect realize models describes choice using ( cartesian; module AtOrder )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models describes using ( restrict )
  open Covers public using ( cartesian )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; Neg; below-refl )
    private module Pools = Covers.AtOrder B R z order using ( module AtCondition )

    module AtCondition (b f p A X : S) (positive : ⟨ Positive B z p ⟩♯)
      (total : (y : S) → ⟨ y ∈ˢ X ⟩♯
        → ⟨ Conditions.Dense (λ q → ∃̄[ x ∶ S ] (x ∈ˢ A) ∧̃ Value B R z b f q y x) p ⟩♯) where

      private module Pool = Pools.AtCondition b f p A X using ( bound; cover; value-member )

      abstract
        covers-all : ⟨ X ⊆ˢ Pool.cover ⟩♯
        covers-all y hy = rec¬¬ (y ∈ˢ Pool.cover)
          (λ { (q , below , values) → rec¬¬ (y ∈ˢ Pool.cover)
            (λ { (x , hx , value) → Pool.value-member y x q hy hx below value }) values })
          (total y hy p (Conditions.below-refl p (fst positive) (snd positive)))

        injection-bound : (μ κ : S) → ⟨ CountableChainCondition μ B R z ⟩♯ → ⟨ CardinalLE A κ ⟩♯
          → ⟨ Conditions.Neg (Collision B R z b f A X) p ⟩♯
          → ⟨ CardinalLE X (cartesian κ μ) ⟩♯
        injection-bound μ κ chain indexed absent = rec¬¬ (CardinalLE X (cartesian κ μ))
          (λ { (F , injection) → Functions.restrict X Pool.cover (cartesian κ μ) F covers-all injection })
          (Pool.bound μ κ chain indexed (fst positive) absent)

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes (axioms Forcing.AxiomSyntax.choice) public
