{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.ChainConditionTransfer {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.ChainCondition 𝒮 using ( Compatible; Antichain; PositiveSubset; CountableChainCondition )
open import Forcing.FunctionSyntax 𝒮 using ( Function; Injection; Injective; CardinalLE )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Choice 𝒮 using ( HasChoice )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.Uniformization
import Forcing.SetFunctions
import Forcing.GraphOperations
import Forcing.ConditionOrder
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) (choice : HasChoice) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( hasPair; hasSeparation; hasUnion )
  private module Selection = Forcing.Uniformization.FromTheory 𝒮 reflect realize models describes choice using ( uniformize-formula )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models describes using ( compose; entry-bounds )
  private module Graphs = Forcing.GraphOperations.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( entry-range; range; range-reading )

  module AlongRelation (B R z : S) (order : ConditionOrder B R z) (C T w : S)
    (φ : Formula S 2)
    (total : (u : S) → ⟨ Positive C w u ⟩♯
      → ⟨ ∃̄[ p ∶ S ] (p ∈ˢ B) ∧̃ ((u ∷ p ∷ []) ⊨ φ) ⟩♯)
    (positive : (u p : S) → ⟨ Positive C w u ⟩♯
      → ⟨ (u ∷ p ∷ []) ⊨ φ ⟩♯ → ⟨ Positive B z p ⟩♯)
    (compatible : (u v p q : S) → ⟨ Positive C w u ⟩♯ → ⟨ Positive C w v ⟩♯
      → ⟨ (u ∷ p ∷ []) ⊨ φ ⟩♯ → ⟨ (v ∷ q ∷ []) ⊨ φ ⟩♯
      → ⟨ Compatible B R z p q ⟩♯ → ⟨ Compatible C T w u v ⟩♯) where

    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( below-refl )

    abstract
      countable-chain-condition : (μ : S) → ⟨ CountableChainCondition μ B R z ⟩♯
        → ⟨ CountableChainCondition μ C T w ⟩♯
      countable-chain-condition μ chain D (inside , apart) = rec¬¬ (CardinalLE D μ)
        selected (Selection.uniformize-formula D B φ (λ u hu → total u (inside u hu)))
        where
        selected : Σ[ g ∶ S ] ⟨ Function D B g ∧̃
          (∀̃[ u ∶ S ] ∀̃[ p ∶ S ] Entry u p g ⇒̃ ((u ∷ p ∷ []) ⊨ φ)) ⟩♯
          → ⟨ CardinalLE D μ ⟩♯
        selected (g , function , correct) = rec¬¬ (CardinalLE D μ)
          (λ { (F , bound) → Functions.compose D A μ g F injection bound })
          (chain A (range-positive , antichain))
          where
          A : S
          A = Graphs.range g

          source-positive : (u p : S) → ⟨ Entry u p g ⟩♯ → ⟨ Positive C w u ⟩♯
          source-positive u p entry = inside u
            (fst (Functions.entry-bounds D B g u p (fst function) entry))

          chosen-positive : (u p : S) → ⟨ Entry u p g ⟩♯ → ⟨ Positive B z p ⟩♯
          chosen-positive u p entry = positive u p (source-positive u p entry) (correct u p entry)

          compatible-injective : (u v p q : S) → ⟨ Entry u p g ⟩♯ → ⟨ Entry v q g ⟩♯
            → ⟨ Compatible B R z p q ⟩♯ → u ≡ v
          compatible-injective u v p q hu hv common = reflect u v (apart u
            (fst (Functions.entry-bounds D B g u p (fst function) hu)) v
            (fst (Functions.entry-bounds D B g v q (fst function) hv))
            (compatible u v p q (source-positive u p hu) (source-positive v q hv)
              (correct u p hu) (correct v q hv) common))

          range-positive : ⟨ PositiveSubset B z A ⟩♯
          range-positive p hp = rec¬¬ (Positive B z p)
            (λ { (u , entry) → chosen-positive u p entry })
            (subst ⟨_⟩♯ (Graphs.range-reading g p) hp)

          antichain : ⟨ Antichain B R z A ⟩♯
          antichain p hp q hq common = rec¬¬ (p ≈ˢ q)
            (λ { (u , hu) → rec¬¬ (p ≈ˢ q)
              (λ { (v , hv) → snd (snd function) u p q
                (hu , subst (λ a → ⟨ Entry a q g ⟩♯)
                  (sym (compatible-injective u v p q hu hv common)) hv) })
              (subst ⟨_⟩♯ (Graphs.range-reading g q) hq) })
            (subst ⟨_⟩♯ (Graphs.range-reading g p) hp)

          injective : ⟨ Injective g ⟩♯
          injective u v p (hu , hv) = realize u v (compatible-injective u v p p hu hv
            ∣ p , Conditions.below-refl p (fst (chosen-positive u p hu)) (snd (chosen-positive u p hu)) ,
              Conditions.below-refl p (fst (chosen-positive u p hu)) (snd (chosen-positive u p hu)) ∣¬¬)

          injection : ⟨ Injection D A g ⟩♯
          injection = ((λ t ht → map¬¬ (λ { (u , rest) → u , map¬¬
            (λ { (p , hu , hp , pair) → p , hu , Graphs.entry-range g u p ∣ t , ht , pair ∣¬¬ , pair }) rest })
            (fst function t ht)) , snd function) , injective

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes (axioms Forcing.AxiomSyntax.choice) public
