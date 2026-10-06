{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.FiniteAvoidance {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( module At )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Choice 𝒮 using ( HasChoice )
open import Forcing.FiniteSets 𝒮 using ( Finite )
open import Forcing.FunctionSyntax 𝒮 using ( Injection )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
import Forcing.AxiomSyntax
import Forcing.SetFunctions
import Forcing.OmegaCardinal
import Forcing.Uniformization

open hPropView 𝒮
open At S id using ( _⊨_ )

Avoided : S → S → Formula S 2 → S → hProp ℓ
Avoided ω X φ n = (n ∈ˢ ω) ⊓ (∀[ x ∶ S ] (x ∈ˢ X) ⇒ (((n ∷ x ∷ []) ⊨ φ) ⇒ ⊥ {ℓ}))

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (models : ModelsZF) (choice : HasChoice) (lem : LEM ℓ) where

  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models using ( compose; entry-bounds )
  private module Omega = Forcing.OmegaCardinal.FromTheory 𝒮 reflect realize models lem using ( module OnNaturals )
  private module Selection = Forcing.Uniformization.FromTheory 𝒮 reflect realize models choice using ( uniformize-formula )

  avoid : (ω X : S) → ⟨ NaturalNumbers ω ⟩ → ⟨ Finite ω X ⟩ → (φ : Formula S 2)
    → ((n m x : S) → ⟨ n ∈ˢ ω ⟩ → ⟨ m ∈ˢ ω ⟩ → ⟨ x ∈ˢ X ⟩
      → ⟨ (n ∷ x ∷ []) ⊨ φ ⟩ → ⟨ (m ∷ x ∷ []) ⊨ φ ⟩ → ⟨ n ≈ˢ m ⟩)
    → ⟨ ∃[ n ∶ S ] Avoided ω X φ n ⟩
  avoid ω X natural finite φ unique with lem (∃[ n ∶ S ] Avoided ω X φ n)
  ... | yes witness = witness
  ... | no absent = rec₁ ⟨ ∃[ n ∶ S ] Avoided ω X φ n ⟩isProp
    (λ { (F , function , correct) → rec₁ ⟨ ∃[ n ∶ S ] Avoided ω X φ n ⟩isProp
      (λ { (bound , hbound , graphs) → rec₁ ⟨ ∃[ n ∶ S ] Avoided ω X φ n ⟩isProp
        (λ { (G , injection) → ⊥*-rec (Numbers.no-finite-injection bound hbound
          (Functions.compose ω X bound F G
            (function , λ n m x (first , second) → unique n m x
              (fst (Functions.entry-bounds ω X F n x (fst function) first))
              (fst (Functions.entry-bounds ω X F m x (fst function) second))
              (snd (Functions.entry-bounds ω X F n x (fst function) first))
              (correct n x first) (correct m x second)) injection)) }) graphs }) finite })
    (Selection.uniformize-formula ω X φ total)
    where
    module Numbers = Omega.OnNaturals ω natural using ( no-finite-injection )

    total : (n : S) → ⟨ n ∈ˢ ω ⟩ → ⟨ ∃[ x ∶ S ] (x ∈ˢ X) ⊓ ((n ∷ x ∷ []) ⊨ φ) ⟩
    total n hn with lem (∃[ x ∶ S ] (x ∈ˢ X) ⊓ ((n ∷ x ∷ []) ⊨ φ))
    ... | yes witness = witness
    ... | no missing = ⊥₀-rec (absent ∣ n , hn ,
      (λ x hx body → lift (missing ∣ x , hx , body ∣₁)) ∣₁)

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) (axioms Forcing.AxiomSyntax.choice) lem public
