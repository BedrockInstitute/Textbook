{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.FormulaEvaluatorAlignment {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; CodedComplete )
open import Compatibility.CardinalSyntax 𝒮 using ( ⋁ )
open import Cubical.Induction.WellFounded using ( WellFounded )
import Forcing.OrdinaryOperations
import Forcing.AtomicEvaluatorAlignment
import Forcing.FormulaLawAlignment
import Forcing.FormulaSemanticUniqueness

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) (accessible : WellFounded _∈ᵗ_) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional )
  private module AtomicComparison = Forcing.AtomicEvaluatorAlignment.FromZFC 𝒮 model lem accessible using ( module AtAlgebra )
  private module FormulaValues = Forcing.FormulaLawAlignment.FromZFC 𝒮 model lem using ( module AtAlgebra )

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) (complete : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    private module Atomic = AtomicComparison.AtAlgebra B L Cm complete R reading using ( module AtImages )
    private module Formulas = FormulaValues.AtAlgebra B L Cm complete R reading using ( module AtNames; module Atomic )

    module AtNames (IsName : S → hProp ℓ) (names-agree : (n : S) → IsName n ≡ Name B n) where

      module Native = Formulas.AtNames IsName names-agree using ( laws; name-valid; value; module Interface )
      open Native.Interface using ( Src; Env; module AtValues )
      private module Uniqueness = Forcing.FormulaSemanticUniqueness.AtAlgebra 𝒮 Sets.extensional B L Cm IsName using ( module Compared )

      module AtImages
        (attain : (a : S) (f : Pt a → Pt B) → S)
        (attain-sub : (a : S) (f : Pt a → Pt B) → ⟨ attain a f ⊆ˢ B ⟩)
        (attain-spec : (a : S) (f : Pt a → Pt B) (b : S)
          → (b ∈ˢ attain a f) ≡ ⋁ S (λ x → ⋁ ⟨ x ∈ˢ a ⟩ (λ h → b ≈ˢ fst (f (x , h))))) where

        module Atomics = Atomic.AtImages attain attain-sub attain-spec using ( equality-agreement; membership-agreement; module Old )
        module Old = Atomics.Old using ( _∈ᴮ_; _≈ᴮ_; ∈ᴮ-lub; ∈ᴮ-ub; ≈ᴮ-glb; ≈ᴮ-lbʳ; ≈ᴮ-lbˡ; ≈ᴮ-sym )

        module AtInterpretation (old : ∀ {k} → Src k → Env k → Pt B)
          (laws : AtValues.InterpLaws Old._≈ᴮ_ Old._∈ᴮ_ old) where

          private module Compared = Uniqueness.Compared Old._≈ᴮ_ Old._∈ᴮ_ Formulas.Atomic.equality Formulas.Atomic.membership old Native.value laws Native.laws (λ σ τ → Atomics.equality-agreement (fst σ) (fst τ) (Native.name-valid σ) (Native.name-valid τ)) (λ σ τ → Atomics.membership-agreement (fst σ) (fst τ) (Native.name-valid σ) (Native.name-valid τ)) using ( agreement )

          agreement : ∀ {k} (φ : Src k) (ν : Env k) → old φ ν ≡ Native.value φ ν
          agreement = Compared.agreement
