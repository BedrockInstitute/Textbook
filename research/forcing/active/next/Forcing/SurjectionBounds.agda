{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.SurjectionBounds {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Choice 𝒮 using ( HasChoice )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; binary; binary-reading )
open import Forcing.FunctionSyntax 𝒮 using ( Function; Injection; Surjective; CardinalLE )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.SetFunctions
import Forcing.Uniformization
import Forcing.GraphOperations
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

private
  inverseSchema : Formula S 3
  inverseSchema = entryAt (suc zero) zero (suc (suc zero))

inverseFormula : S → Formula S 2
inverseFormula F = binary inverseSchema (F ∷ [])

inverse-formula-reading : (F y x : S)
  → ((y ∷ x ∷ []) ⊨ inverseFormula F) ≡ Entry x y F
inverse-formula-reading F y x = binary-reading inverseSchema (F ∷ []) y x

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) (choice : HasChoice) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( hasPair; hasSeparation; hasUnion )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models describes using ( entry-bounds )
  private module Selection = Forcing.Uniformization.FromTheory 𝒮 reflect realize models describes choice using ( uniformize-formula )
  private module Graphs = Forcing.GraphOperations.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( entry-range; range; range-reading )
  open Graphs public using ( range; range-reading )

  inverse : (A B F : S) → ⟨ Function A B F ⟩♯ → ⟨ Surjective A B F ⟩♯
    → ⟨ ∃̄[ G ∶ S ] Injection B A G ∧̃
      (∀̃[ y ∶ S ] ∀̃[ x ∶ S ] Entry y x G ⇒̃ Entry x y F) ⟩♯
  inverse A B F function onto = map¬¬ (λ { (G , inverseFunction , correct) →
    G , (inverseFunction , λ y z x (hy , hz) → snd (snd function) x y z
      (reading correct y x hy , reading correct z x hz)) , reading correct })
    (Selection.uniformize-formula B A (inverseFormula F)
      (λ y hy → map¬¬ (λ { (x , hx , entry) → x , hx ,
        subst ⟨_⟩♯ (sym (inverse-formula-reading F y x)) entry }) (onto y hy)))
    where
    reading : {G : S}
      → ((y x : S) → ⟨ Entry y x G ⟩♯ → ⟨ (y ∷ x ∷ []) ⊨ inverseFormula F ⟩♯)
      → (y x : S) → ⟨ Entry y x G ⟩♯ → ⟨ Entry x y F ⟩♯
    reading correct y x entry = subst ⟨_⟩♯ (inverse-formula-reading F y x) (correct y x entry)

  surjection-bound : (A B F : S) → ⟨ Function A B F ⟩♯ → ⟨ Surjective A B F ⟩♯
    → ⟨ CardinalLE B A ⟩♯
  surjection-bound A B F function onto = map¬¬ (λ { (G , injection , correct) → G , injection })
    (inverse A B F function onto)

  range-bound : (A B F : S) → ⟨ Function A B F ⟩♯ → ⟨ CardinalLE (range F) A ⟩♯
  range-bound A B F function = surjection-bound A (range F) F rangeFunction onto
    where
    rangeFunction : ⟨ Function A (range F) F ⟩♯
    rangeFunction = (λ p hp → map¬¬ (λ { (x , values) → x , map¬¬
      (λ { (y , hx , hy , pair) → y , hx , Graphs.entry-range F x y ∣ p , hp , pair ∣¬¬ , pair }) values })
      (fst function p hp)) , snd function

    onto : ⟨ Surjective A (range F) F ⟩♯
    onto y hy = map¬¬ (λ { (x , entry) → x ,
      fst (Functions.entry-bounds A B F x y (fst function) entry) , entry })
      (subst ⟨_⟩♯ (range-reading F y) hy)

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes (axioms Forcing.AxiomSyntax.choice) public
