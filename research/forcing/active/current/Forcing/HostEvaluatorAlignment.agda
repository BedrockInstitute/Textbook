{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.HostEvaluatorAlignment {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.NameRecursion 𝒮 using ( Child )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; CodedComplete; _≤ᴮ_ )
open import Compatibility.CardinalSyntax 𝒮 using ( ⋁ )
open import Cubical.Induction.WellFounded using ( WellFounded )
open import Compatibility.TruthAlgebra using ( TruthAlgebra )
open import Compatibility.BooleanTheory using ( module BooleanAlgebra )
import Forcing.OrdinaryOperations
import Forcing.NameRecursion
import Forcing.NameSupportAlignment
import Forcing.FormulaEvaluatorAlignment
import Compatibility.HostSemantics

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) (accessible : WellFounded _∈ᵗ_) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional )
  private module Recursion = Forcing.NameRecursion.WithAccessibility 𝒮 accessible using ( module PairRecursion; module Recursion )
  private module Supports = Forcing.NameSupportAlignment.FromZFC 𝒮 model using ( module AtWeights )
  private module FormulaComparison = Forcing.FormulaEvaluatorAlignment.FromZFC 𝒮 model lem accessible using ( module AtAlgebra )

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) (complete : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    private module Support = Supports.AtWeights B using ( support; support-out; module AtAlgebra )
    private module Weight = Support.AtAlgebra L complete using ( weight )
    private module Compare = FormulaComparison.AtAlgebra B L Cm complete R reading using ( module AtNames )
    open Lattice L
    open Complement Cm

    module AtNames (IsName : S → hProp ℓ) (names-agree : (n : S) → IsName n ≡ Name B n) where

      module Values = Compare.AtNames IsName names-agree using ( module AtImages; module Native )

      module AtImages
        (attain : (a : S) (f : Pt a → Pt B) → S)
        (attain-sub : (a : S) (f : Pt a → Pt B) → ⟨ attain a f ⊆ˢ B ⟩)
        (attain-spec : (a : S) (f : Pt a → Pt B) (b : S)
          → (b ∈ˢ attain a f) ≡ ⋁ S (λ x → ⋁ ⟨ x ∈ˢ a ⟩ (λ h → b ≈ˢ fst (f (x , h))))) where

        module Old = Values.AtImages attain attain-sub attain-spec using ( module AtInterpretation; module Old )
        private module Atomic = Old.Old using ( _∈ᴮ_; _≈ᴮ_; ∈ᴮ-lub; ∈ᴮ-ub; ≈ᴮ-glb; ≈ᴮ-lbʳ; ≈ᴮ-lbˡ; ≈ᴮ-sym )

        module AtReference (𝕋 : TruthAlgebra ℓ (ℓ-suc ℓ))
          (boolean : BooleanAlgebra.BooleanLaws 𝕋)
          (host-complete : BooleanAlgebra.CompleteHost 𝕋) where

          private module Truth = TruthAlgebra 𝕋 using ( _⊓_; _⊔_; ¬_; Ω; ⊤; ⊥ )
          private module Algebra = BooleanAlgebra 𝕋 using ( _≤_ )

          module AtReading
            (_⊑ᴿ_ : Truth.Ω → Truth.Ω → Type ℓ)
            (isProp⊑ᴿ : (U V : Truth.Ω) → isProp (U ⊑ᴿ V))
            (to-order : (U V : Truth.Ω) → U ⊑ᴿ V → Algebra._≤_ U V)
            (from-order : (U V : Truth.Ω) → Algebra._≤_ U V → U ⊑ᴿ V)
            (reads : Pt B → Truth.Ω)
            (reads-injective : (u v : Pt B) → reads u ≡ reads v → u ≡ v)
            (reads-top : reads ⊤ᴮ ≡ Truth.⊤)
            (reads-bottom : reads ⊥ᴮ ≡ Truth.⊥)
            (reads-meet : (u v : Pt B) → reads (u ⊓ᴮ v) ≡ Truth._⊓_ (reads u) (reads v))
            (reads-complement : (u : Pt B) → reads (¬ᴮ u) ≡ Truth.¬_ (reads u))
            (reads-join : (u v : Pt B) → reads (u ⊔ᴮ v) ≡ Truth._⊔_ (reads u) (reads v))
            (reads-order : (u v : Pt B) → ⟨ u ≤ᴮ v ⟩ → reads u ⊑ᴿ reads v)
            (reads-reflects-order : (u v : Pt B) → reads u ⊑ᴿ reads v → ⟨ u ≤ᴮ v ⟩) where

            module Host = Compatibility.HostSemantics.Reference 𝒮 Sets.extensional 𝕋 boolean host-complete IsName Child Recursion.Recursion.result Recursion.PairRecursion.result Recursion.PairRecursion.computation Support.support Support.support-out (λ n x → reads (Weight.weight n x)) using ( Env; Src; _⊫_; module Coded )
            module Agreement = Host.Coded.Agreement B L Cm complete Weight.weight _⊑ᴿ_ isProp⊑ᴿ to-order from-order reads reads-injective reads-top reads-bottom reads-meet reads-complement reads-join reads-order reads-reflects-order (λ n x → refl) Atomic._≈ᴮ_ Atomic._∈ᴮ_ Atomic.∈ᴮ-ub Atomic.∈ᴮ-lub Atomic.≈ᴮ-lbˡ Atomic.≈ᴮ-lbʳ Atomic.≈ᴮ-glb Atomic.≈ᴮ-sym using ( ReadsInf; ReadsSup; module Formulas )

            module AtInterpretation (old : ∀ {k} → Host.Src k → Host.Env k → Pt B)
              (laws : Values.Native.Interface.AtValues.InterpLaws Atomic._≈ᴮ_ Atomic._∈ᴮ_ old) where

              private module Clauses = Values.Native.Interface.AtValues.InterpLaws laws using ( law-⇒; law-∀-glb; law-∀-lb; law-∀∈-glb; law-∀∈-lb; law-∃-lub; law-∃-ub; law-∃∈-lub; law-∃∈-ub; law-∈; law-∧; law-∨; law-≐; law-⊥ )
              private module Comparison = Old.AtInterpretation old laws using ( agreement )
              private module Formulas = Agreement.Formulas old Clauses.law-∈ Clauses.law-≐ Clauses.law-∧ Clauses.law-∨ Clauses.law-⇒ Clauses.law-⊥ Clauses.law-∃-ub Clauses.law-∃-lub Clauses.law-∀-lb Clauses.law-∀-glb Clauses.law-∃∈-ub Clauses.law-∃∈-lub Clauses.law-∀∈-lb Clauses.law-∀∈-glb using ( formula-agrees )

              agreement : Agreement.ReadsSup → Agreement.ReadsInf
                → ∀ {k} (φ : Host.Src k) (ν : Host.Env k)
                → reads (Values.Native.value φ ν) ≡ Host._⊫_ ν φ
              agreement rs ri φ ν = cong reads (sym (Comparison.agreement φ ν)) ∙ Formulas.formula-agrees rs ri φ ν
