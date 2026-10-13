{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.FiniteAvoidance {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Choice 𝒮 using ( HasChoice )
open import Forcing.FiniteSets 𝒮 using ( Finite )
open import Forcing.FunctionSyntax 𝒮 using ( Injection )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
import Forcing.AxiomSyntax
import Forcing.SetFunctions
import Forcing.OmegaCardinal
import Forcing.Uniformization
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ¬̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; byCases; rec¬¬; ∣_∣¬¬ )


open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Avoided : S → S → Formula S 2 → S → Ω♯ (ℓ-suc ℓ)
Avoided ω X φ n = (n ∈ˢ ω) ∧̃ (∀̃[ x ∶ S ] (x ∈ˢ X) ⇒̃ (((n ∷ x ∷ []) ⊨ φ) ⇒̃ ⊥̃))

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) (choice : HasChoice) where

  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models describes using ( compose; entry-bounds )
  private module Omega = Forcing.OmegaCardinal.FromTheory 𝒮 reflect realize models describes using ( module OnNaturals )
  private module Selection = Forcing.Uniformization.FromTheory 𝒮 reflect realize models describes choice using ( uniformize-formula )

  avoid : (ω X : S) → ⟨ NaturalNumbers ω ⟩♯ → ⟨ Finite ω X ⟩♯ → (φ : Formula S 2)
    → ((n m x : S) → ⟨ n ∈ˢ ω ⟩♯ → ⟨ m ∈ˢ ω ⟩♯ → ⟨ x ∈ˢ X ⟩♯
      → ⟨ (n ∷ x ∷ []) ⊨ φ ⟩♯ → ⟨ (m ∷ x ∷ []) ⊨ φ ⟩♯ → ⟨ n ≈ˢ m ⟩♯)
    → ⟨ ∃̄[ n ∶ S ] Avoided ω X φ n ⟩♯
  avoid ω X natural finite φ unique = byCases (∃̄[ n ∶ S ] Avoided ω X φ n) (∃̄[ n ∶ S ] Avoided ω X φ n)
    (λ witness → witness)
    λ absent → rec¬¬ (∃̄[ n ∶ S ] Avoided ω X φ n)
      (λ { (F , function , correct) → rec¬¬ (∃̄[ n ∶ S ] Avoided ω X φ n)
        (λ { (bound , hbound , graphs) → rec¬¬ (∃̄[ n ∶ S ] Avoided ω X φ n)
          (λ { (G , injection) → ⊥*-rec (Numbers.no-finite-injection bound hbound
            (Functions.compose ω X bound F G
              (function , λ n m x (first , second) → unique n m x
                (fst (Functions.entry-bounds ω X F n x (fst function) first))
                (fst (Functions.entry-bounds ω X F m x (fst function) second))
                (snd (Functions.entry-bounds ω X F n x (fst function) first))
                (correct n x first) (correct m x second)) injection)) }) graphs }) finite })
      (Selection.uniformize-formula ω X φ (total absent))
    where
    module Numbers = Omega.OnNaturals ω natural using ( no-finite-injection )

    total : ⟨ ¬̃ (∃̄[ n ∶ S ] Avoided ω X φ n) ⟩♯ → (n : S) → ⟨ n ∈ˢ ω ⟩♯ → ⟨ ∃̄[ x ∶ S ] (x ∈ˢ X) ∧̃ ((n ∷ x ∷ []) ⊨ φ) ⟩♯
    total absent n hn = byCases (∃̄[ x ∶ S ] (x ∈ˢ X) ∧̃ ((n ∷ x ∷ []) ⊨ φ))
      (∃̄[ x ∶ S ] (x ∈ˢ X) ∧̃ ((n ∷ x ∷ []) ⊨ φ)) (λ witness → witness)
      λ missing → ⊥*-rec (absent ∣ n , hn , (λ x hx body → missing ∣ x , hx , body ∣¬¬) ∣¬¬)

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes (axioms Forcing.AxiomSyntax.choice) public
