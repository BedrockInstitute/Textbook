{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.PureBooleanValidity {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; CodedComplete )
open import Forcing.AxiomSyntax using ( PureFormula )
import Forcing.OrdinaryOperations
import Forcing.BooleanValidity
import Forcing.BooleanAxiomValues
import Forcing.FormulaValueInterpretation
open import Cubical.Data.Empty using () renaming ( elim to ⊥₀-elim )

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional; hasPair; hasPower; hasSeparation; hasUnion )
  private module Validity = Forcing.BooleanValidity.WithOperations 𝒮 equality-reflects equality-realizes Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( module AtAlgebra )

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L)
    (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    value : ∀ {n} → PureFormula n → Vec S n → Pt B
    value = Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.value 𝒮 model lem B L Cm Kc R reading

    module WithNames (ν : ⊥₀ → Σ[ t ∶ S ] ⟨ Name B t ⟩) where

      private module Valid = Validity.AtAlgebra.WithConstants lem B L Cm Kc R reading
                                ⊥₀ (λ c → fst (ν c)) (λ c → snd (ν c)) using ( top-if-forced; module Compiled; module Values )
      module Compiled = Valid.Compiled using ( Forces )
      open Valid.Values.Formulas using ( Named )

      opaque
        unfolding Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.value

        value-agreement : ∀ {n} (φ : PureFormula n) (γ : Vec S n)
          → Valid.Values.value φ γ ≡ value φ γ
        value-agreement φ γ = Forcing.FormulaValueInterpretation.FromZFC.AtAlgebra.empty-interpretation-agreement
          𝒮 model lem B L Cm Kc R reading
          ((λ c → fst (ν c)) , (λ c → snd (ν c))) (⊥₀-rec , ⊥₀-elim) φ γ

      abstract
        top-if-forced : ∀ {n} (φ : PureFormula n) (γ : Vec S n) → Named γ
          → ((p : S) → ⟨ Positive B (fst (Lattice.⊥ᴮ L)) p ⟩ → ⟨ Compiled.Forces φ γ p ⟩)
          → value φ γ ≡ Lattice.⊤ᴮ L
        top-if-forced φ γ named forced = sym (value-agreement φ γ)
          ∙ Valid.top-if-forced φ γ named forced
