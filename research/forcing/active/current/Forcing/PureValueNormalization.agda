{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.PureValueNormalization {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; CodedComplete )
open import Forcing.AxiomSyntax using ( PureFormula )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.FormulaBoolean
import Forcing.FormulaValueInterpretation
import Forcing.BooleanAxiomValues
open import Cubical.Data.Empty using () renaming ( elim to ⊥₀-elim )

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) (Kc : CodedComplete B L) (R : S)
    (reading target : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    module WithInterpretation (ι : ⊥₀ → S) (constants : (c : ⊥₀) → ⟨ Name B (ι c) ⟩) where

      source-value : ∀ {n} → PureFormula n → Vec S n → Pt B
      source-value = Forcing.FormulaBoolean.FromZFC.AtAlgebra.WithConstants.value
        𝒮 model lem B L Cm Kc R reading ⊥₀ ι constants

      target-value : ∀ {n} → PureFormula n → Vec S n → Pt B
      target-value = Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.value
        𝒮 model lem B L Cm Kc R target

      opaque
        unfolding Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.value

        agreement : ∀ {n} (φ : PureFormula n) (γ : Vec S n) → source-value φ γ ≡ target-value φ γ
        agreement φ γ = Forcing.FormulaValueInterpretation.FromZFC.AtAlgebra.empty-interpretation-agreement
          𝒮 model lem B L Cm Kc R reading (ι , constants) (⊥₀-rec , ⊥₀-elim) φ γ
          ∙ cong (λ read → Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.value
            𝒮 model lem B L Cm Kc R read φ γ)
            (funExt (λ p → funExt (λ q → isSetHProp _ _ (reading p q) (target p q))))
