{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CCCPossibleCover {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.PossibleValueSyntax 𝒮 using ( Value; Collision; Possible )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.ChainCondition 𝒮 using ( CountableChainCondition )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE )
open import Forcing.Fibers 𝒮 using ( Fiber )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Choice 𝒮 using ( HasChoice )
open import Forcing.PossibleCoverSyntax 𝒮 using ( coverFormula; cover-reading; possibleFormula; possible-reading )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.CoverBounds
import Forcing.CCCFibers
import Forcing.ConditionOrder
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) (choice : HasChoice) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( hasSeparation )
  private module Covers = Forcing.CoverBounds.FromTheory 𝒮 reflect realize models describes choice using ( actual-cover-bound; cartesian; cartesian-reading )
  private module Fibers = Forcing.CCCFibers.FromTheory 𝒮 reflect realize models describes choice using ( module AtOrder )
  open Covers public using ( cartesian; cartesian-reading )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Neg )
    private module Bounds = Fibers.AtOrder B R z order using ( fiber-bound )

    module AtCondition (b f p A X : S) where

      private
        supplier = Sets.hasSeparation X (coverFormula B R z b f p A)

      cover : S
      cover = ℩ supplier

      reading : (y : S) → (y ∈ˢ cover)
        ≡ ((y ∈ˢ X) ∧̃ (∃̄[ x ∶ S ] (x ∈ˢ A) ∧̃ Possible B R z b f p y x))
      reading y = ℩-spec supplier y ∙ cong ((y ∈ˢ X) ∧̃_) (cover-reading B R z b f p A y)

      subset : ⟨ cover ⊆ˢ X ⟩♯
      subset y hy = fst (subst ⟨_⟩♯ (reading y) hy)

      possible-member : (y x : S) → ⟨ y ∈ˢ X ⟩♯ → ⟨ x ∈ˢ A ⟩♯
        → ⟨ Possible B R z b f p y x ⟩♯ → ⟨ y ∈ˢ cover ⟩♯
      possible-member y x hy hx possible = subst ⟨_⟩♯ (sym (reading y)) (hy , ∣ x , hx , possible ∣¬¬)

      value-member : (y x q : S) → ⟨ y ∈ˢ X ⟩♯ → ⟨ x ∈ˢ A ⟩♯
        → ⟨ Below B R z q p ⟩♯ → ⟨ Value B R z b f q y x ⟩♯ → ⟨ y ∈ˢ cover ⟩♯
      value-member y x q hy hx below value = possible-member y x hy hx ∣ q , below , value ∣¬¬

      abstract
        bound : (μ κ : S) → ⟨ CountableChainCondition μ B R z ⟩♯ → ⟨ CardinalLE A κ ⟩♯
          → ⟨ p ∈ˢ B ⟩♯ → ⟨ Conditions.Neg (Collision B R z b f A X) p ⟩♯
          → ⟨ CardinalLE cover (cartesian κ μ) ⟩♯
        bound μ κ chain indexed hp absent = Covers.actual-cover-bound A cover κ μ φ indexed fiber-bound
          (λ y hy → map¬¬ (λ { (x , hx , possible) → x , hx ,
            subst ⟨_⟩♯ (sym (possible-reading B R z b f p x y)) possible })
            (snd (subst ⟨_⟩♯ (reading y) hy)))
          where
          φ : Formula S 2
          φ = possibleFormula B R z b f p

          fiber-bound : (x : S) → ⟨ x ∈ˢ A ⟩♯ → (D : S) → ⟨ Fiber φ cover x D ⟩♯ → ⟨ CardinalLE D μ ⟩♯
          fiber-bound x hx D law = Bounds.fiber-bound μ b f p A X x D chain hp hx absent
            (λ y → Ω♯≡
              (λ hy → let known = fst (law y) hy
                in fst (subst ⟨_⟩♯ (reading y) (fst known)) ,
                  subst ⟨_⟩♯ (possible-reading B R z b f p x y) (snd known))
              (λ { (hy , possible) → snd (law y)
                (possible-member y x hy hx possible ,
                  subst ⟨_⟩♯ (sym (possible-reading B R z b f p x y)) possible) }))

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes (axioms Forcing.AxiomSyntax.choice) public
