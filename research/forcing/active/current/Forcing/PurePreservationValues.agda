{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.PurePreservationValues {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.HartogsSyntax 𝒮 using ( Hartogs; hartogsAt )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers; naturalAt )
open import Forcing.ChainCondition 𝒮 using ( CountableChainCondition )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; CodedComplete )
open import Forcing.AxiomSyntax using ( PureFormula )
import Forcing.BooleanAxiomValues
import Forcing.FormulaValueInterpretation
import Forcing.BooleanPreservationValues
open import Cubical.Data.Empty using () renaming ( elim to ⊥₀-elim )

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module General = Forcing.BooleanPreservationValues.FromZFC 𝒮 model lem using ( module AtAlgebra; module Checks )
  module Checks = General.Checks using ( check )

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L)
    (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    private module Algebra = General.AtAlgebra B L Cm Kc R reading using ( top; top-member; module WithConstants )
    open Algebra public using ( top; top-member )

    private
      empty-name : ⊥₀ → Σ[ t ∶ S ] ⟨ Name B t ⟩
      empty-name ()

    private module Preserved = Algebra.WithConstants ⊥₀ empty-name using ( first-hartogs-value; natural-value; second-hartogs-value; module Values )
    open Preserved.Values.Formulas public using ( Named )

    value : ∀ {n} → PureFormula n → Vec S n → Pt B
    value = Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.value 𝒮 model lem B L Cm Kc R reading

    opaque
      unfolding Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.value

      value-agreement : ∀ {n} (φ : PureFormula n) (γ : Vec S n)
        → Preserved.Values.value φ γ ≡ value φ γ
      value-agreement φ γ = Forcing.FormulaValueInterpretation.FromZFC.AtAlgebra.empty-interpretation-agreement
        𝒮 model lem B L Cm Kc R reading
        ((λ c → fst (empty-name c)) , (λ c → snd (empty-name c))) (⊥₀-rec , ⊥₀-elim) φ γ

    private
      to-pure : ∀ {n} (φ : PureFormula n) (γ : Vec S n)
        → Preserved.Values.value φ γ ≡ Lattice.⊤ᴮ L → value φ γ ≡ Lattice.⊤ᴮ L
      to-pure φ γ supplied = sym (value-agreement φ γ) ∙ supplied

    abstract
      natural-top : ∀ {n} (A : Fin n) (γ : Vec S n) → Named γ → (ω : S)
        → ⟨ NaturalNumbers ω ⟩ → lookup A γ ≡ Checks.check top ω
        → value (naturalAt A) γ ≡ Lattice.⊤ᴮ L
      natural-top A γ named ω natural atW = to-pure (naturalAt A) γ
        (Preserved.natural-value A γ named ω natural atW)

      first-hartogs-top : ∀ {n} (A D : Fin n) (γ : Vec S n) → Named γ → (ω H : S)
        → ⟨ NaturalNumbers ω ⟩ → ⟨ Hartogs H ω ⟩
        → lookup A γ ≡ Checks.check top H → lookup D γ ≡ Checks.check top ω
        → ⟨ CountableChainCondition ω B R (fst (Lattice.⊥ᴮ L)) ⟩
        → value (hartogsAt A D) γ ≡ Lattice.⊤ᴮ L
      first-hartogs-top A D γ named ω H natural first atH atW chain = to-pure (hartogsAt A D) γ
        (Preserved.first-hartogs-value A D γ named ω H natural first atH atW chain)

      second-hartogs-top : ∀ {n} (A D : Fin n) (γ : Vec S n) → Named γ → (ω H J : S)
        → ⟨ NaturalNumbers ω ⟩ → ⟨ Hartogs H ω ⟩ → ⟨ Hartogs J H ⟩
        → lookup A γ ≡ Checks.check top J → lookup D γ ≡ Checks.check top H
        → ⟨ CountableChainCondition ω B R (fst (Lattice.⊥ᴮ L)) ⟩
        → value (hartogsAt A D) γ ≡ Lattice.⊤ᴮ L
      second-hartogs-top A D γ named ω H J natural first second atJ atH chain = to-pure (hartogsAt A D) γ
        (Preserved.second-hartogs-value A D γ named ω H J natural first second atJ atH chain)
