{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.CCCFibers {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; _∧̇_ )
open import FOL.Semantics 𝒮 using ( module At )
open import Forcing.Coding 𝒮 using ( Entry; binary; binary-reading )
open import Forcing.AtomicSyntax 𝒮 using ( Below; belowAt )
open import Forcing.PossibleValueSyntax 𝒮 using ( Value; Collision; Possible; valueAt )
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
import Forcing.PossibleValueSyntax

open hPropView 𝒮
open At S id using ( _⊨_ )

private
  i₀ i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈ : Fin 9
  i₀ = zero
  i₁ = suc zero
  i₂ = suc (suc zero)
  i₃ = suc (suc (suc zero))
  i₄ = suc (suc (suc (suc zero)))
  i₅ = suc (suc (suc (suc (suc zero))))
  i₆ = suc (suc (suc (suc (suc (suc zero)))))
  i₇ = suc (suc (suc (suc (suc (suc (suc zero))))))
  i₈ = suc (suc (suc (suc (suc (suc (suc (suc zero)))))))

  conditionSchema : Formula S 9
  conditionSchema = belowAt i₂ i₃ i₄ i₁ i₇ ∧̇ valueAt i₂ i₃ i₄ i₅ i₆ i₁ i₀ i₈

conditionFormula : S → S → S → S → S → S → S → Formula S 2
conditionFormula B R z b f p x = binary conditionSchema (B ∷ R ∷ z ∷ b ∷ f ∷ p ∷ x ∷ [])

condition-reading : (B R z b f p x y q : S)
  → ((y ∷ q ∷ []) ⊨ conditionFormula B R z b f p x)
    ≡ (Below B R z q p ⊓ Value B R z b f q y x)
condition-reading B R z b f p x y q = binary-reading conditionSchema
  (B ∷ R ∷ z ∷ b ∷ f ∷ p ∷ x ∷ []) y q

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (models : ModelsZF) (choice : HasChoice) (lem : LEM ℓ) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models using ( hasPair; hasSeparation; hasUnion )
  private module Selection = Forcing.Uniformization.FromTheory 𝒮 reflect realize models choice using ( uniformize-formula )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models using ( compose; entry-bounds )
  private module Graphs = Forcing.GraphOperations.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( entry-range; range; range-reading )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Neg; below-refl; below-trans )
    private module Values = Forcing.PossibleValueSyntax.AtOrder 𝒮 B R z order using ( value-lower )

    fiber-bound : (μ b f p X Y x D : S)
      → ⟨ CountableChainCondition μ B R z ⟩ → ⟨ p ∈ˢ B ⟩ → ⟨ x ∈ˢ X ⟩
      → ⟨ Conditions.Neg (Collision B R z b f X Y) p ⟩
      → ((y : S) → (y ∈ˢ D) ≡ ((y ∈ˢ Y) ⊓ Possible B R z b f p y x))
      → ⟨ CardinalLE D μ ⟩
    fiber-bound μ b f p X Y x D chain hp hx no-collision law = rec₁ ⟨ CardinalLE D μ ⟩isProp
      selected (Selection.uniformize-formula D B (conditionFormula B R z b f p x) total)
      where
      total : (y : S) → ⟨ y ∈ˢ D ⟩
        → ⟨ ∃[ q ∶ S ] (q ∈ˢ B) ⊓ ((y ∷ q ∷ []) ⊨ conditionFormula B R z b f p x) ⟩
      total y hy = map₁ (λ { (q , hq , value) → q , fst hq ,
        subst ⟨_⟩ (sym (condition-reading B R z b f p x y q)) (hq , value) })
        (snd (subst ⟨_⟩ (law y) hy))

      selected : Σ[ g ∶ S ] ⟨ Function D B g ⊓
        (∀[ y ∶ S ] ∀[ q ∶ S ] Entry y q g ⇒ ((y ∷ q ∷ []) ⊨ conditionFormula B R z b f p x)) ⟩
        → ⟨ CardinalLE D μ ⟩
      selected (g , function , correct) = rec₁ ⟨ CardinalLE D μ ⟩isProp
        (λ { (F , bound) → Functions.compose D A μ g F injection bound }) (chain A (positive , antichain))
        where
        A = Graphs.range g

        chosen : (y q : S) → ⟨ Entry y q g ⟩ → ⟨ Below B R z q p ⊓ Value B R z b f q y x ⟩
        chosen y q entry = subst ⟨_⟩ (condition-reading B R z b f p x y q) (correct y q entry)

        source-member : (y q : S) → ⟨ Entry y q g ⟩ → ⟨ y ∈ˢ Y ⟩
        source-member y q entry = fst (subst ⟨_⟩ (law y)
          (fst (Functions.entry-bounds D B g y q (fst function) entry)))

        compatible-injective : (y v q r : S) → ⟨ Entry y q g ⟩ → ⟨ Entry v r g ⟩
          → ⟨ Compatible B R z q r ⟩ → y ≡ v
        compatible-injective y v q r hy hv compatible = decide (lem (y ≈ˢ v))
          where
          hq = chosen y q hy
          hr = chosen v r hv

          decide : Dec ⟨ y ≈ˢ v ⟩ → y ≡ v
          decide (yes equal) = reflect y v equal
          decide (no distinct) = ⊥*-rec (rec₁ ⟨ ⊥ {ℓ} ⟩isProp
            (λ { (w , hwq , hwr) → no-collision w
              (Conditions.below-trans p q w hp hwq (fst hq))
              ∣ x , ∣ y , ∣ v , hx , source-member y q hy , source-member v r hv , (λ same → ⊥₀-rec (distinct same)) ,
                Values.value-lower b f y x q w (fst (fst hq)) hwq (snd hq) ,
                Values.value-lower b f v x r w (fst (fst hr)) hwr (snd hr) ∣₁ ∣₁ ∣₁ }) compatible)

        positive : ⟨ PositiveSubset B z A ⟩
        positive q hq = rec₁ ⟨ (q ∈ˢ B) ⊓ ((q ≈ˢ z) ⇒ ⊥ {ℓ}) ⟩isProp
          (λ { (y , entry) → fst (fst (chosen y q entry)) , fst (snd (fst (chosen y q entry))) })
          (subst ⟨_⟩ (Graphs.range-reading g q) hq)

        antichain : ⟨ Antichain B R z A ⟩
        antichain q hq r hr compatible = rec₁ ⟨ q ≈ˢ r ⟩isProp
          (λ { (y , hy) → rec₁ ⟨ q ≈ˢ r ⟩isProp
            (λ { (v , hv) → snd (snd function) y q r
              (hy , subst (λ a → ⟨ Entry a r g ⟩)
                (sym (compatible-injective y v q r hy hv compatible)) hv) })
            (subst ⟨_⟩ (Graphs.range-reading g r) hr) })
          (subst ⟨_⟩ (Graphs.range-reading g q) hq)

        injective : ⟨ Injective g ⟩
        injective y v q (hy , hv) = realize y v (compatible-injective y v q q hy hv
          ∣ q , Conditions.below-refl q (fst (fst (chosen y q hy)))
            (fst (snd (fst (chosen y q hy)))) ,
            Conditions.below-refl q (fst (fst (chosen y q hy)))
              (fst (snd (fst (chosen y q hy)))) ∣₁)

        injection : ⟨ Injection D A g ⟩
        injection = ((λ t ht → map₁ (λ { (y , rest) → y , map₁
          (λ { (q , hy , hq , pair) → q , hy , Graphs.entry-range g y q ∣ t , ht , pair ∣₁ , pair }) rest })
          (fst function t ht)) , snd function) , injective

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) (axioms Forcing.AxiomSyntax.choice) lem public
