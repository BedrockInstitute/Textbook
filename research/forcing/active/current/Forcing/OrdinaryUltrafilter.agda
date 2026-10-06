{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.OrdinaryUltrafilter {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Generic 𝒮 using ( Filter )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; CodedComplete )
open import Forcing.AxiomSyntax using ( ZFCAxiom; zfcSentence; foundationSentence )
import Forcing.UltrafilterTruth
import Forcing.FormulaFullness
import Forcing.FormulaFullnessConstruction
import Forcing.OrdinaryOperations
import Forcing.OrdinaryWellOrder
import Forcing.OrdinaryTheory
import Forcing.Foundation
import FOL.Semantics

open hPropView 𝒮
open At S id using ( _⊨_ )

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional; hasCollection; hasEmpty; hasPair; hasPower; hasSeparation; hasUnion )
  private module Truths = Forcing.UltrafilterTruth.WithOperations 𝒮 (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model) Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( module AtAlgebra )

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    private module General = Truths.AtAlgebra lem B L Cm Kc R reading using ( module AtUltrafilter )

    module AtUltrafilter (U : S → hProp ℓ) (filter : Filter B R (fst (Lattice.⊥ᴮ L)) U)
      (decides : (b : Pt B) → ⟨ U (fst b) ⊔ U (fst (Complement.¬ᴮ_ Cm b)) ⟩) where

      private module Constructed = General.AtUltrafilter U filter decides
      open Constructed public
        using ( ValidName; Carrier; value; membership; structure; representative; point
              ; names; values; EnvVal; env-cons; env-values; lift-environment; lift-formula
              ; module Quotient; module Acceptance )

      inhabitant : Carrier
      inhabitant = point (℩ Sets.hasEmpty) (λ x hx → subst ⟨_⟩ (℩-spec Sets.hasEmpty x) hx)

      module WithConstants {κ} (K : Type κ) (ν : K → ValidName) where

        private module Interpreted = Constructed.WithConstants K ν using ( termName; module FormulaValues; module Logical; module Model; module Values; module WithFullness )
        open Interpreted public using ( module Values; module Model; module Logical; termName )

        abstract
          supplied-fullness : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n)
            → Values.Formulas.Named γ → ⟨ Interpreted.FormulaValues.Fullness φ γ ⟩
          supplied-fullness φ γ named =
            Forcing.FormulaFullnessConstruction.WithOperations.AtAlgebra.WithConstants.WithWitnesses.fullness 𝒮
              (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model)
              Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower
              lem B L Cm Kc R reading K (λ c → fst (ν c)) (λ c → snd (ν c))
              Sets.hasCollection (Forcing.OrdinaryWellOrder.FromZFC.hasWellOrder 𝒮 model lem) φ γ named

        open Interpreted.WithFullness supplied-fullness public
          using ( boolean-model-truth; boolean-truth; forcing-truth; sentence-from-top )

      private module Named = WithConstants ValidName id using ( supplied-fullness )
      module LiteralTruth = Constructed.WithLiteralFullness Named.supplied-fullness
      module Sentences = WithConstants ⊥₀ ⊥₀-rec using ( sentence-from-top; module Model; module Values )
      module Theory = Forcing.OrdinaryTheory structure using ( ModelsZFC; OrdinaryZFC )
      module Foundation = Forcing.Foundation structure using ( HasFoundation )

      foundation-from-top : Sentences.Values.value foundationSentence [] ≡ Lattice.⊤ᴮ L
        → Foundation.HasFoundation
      foundation-from-top = Sentences.sentence-from-top foundationSentence

      module WithTopValues
        (top-values : (axiom : ZFCAxiom) → Sentences.Values.value (zfcSentence axiom) [] ≡ Lattice.⊤ᴮ L) where

        modelsZFC : Theory.ModelsZFC
        modelsZFC axiom = subst ⟨_⟩
          (cong (λ ι → FOL.Semantics.At._⊨_ structure ⊥₀ ι [] (zfcSentence axiom)) (funExt (λ ())))
          (Sentences.sentence-from-top (zfcSentence axiom) (top-values axiom))

        ordinaryZFC : Theory.OrdinaryZFC
        ordinaryZFC = record
          { point = inhabitant
          ; equality-reflects = λ x y h → h
          ; equality-realizes = λ x y h → h
          ; axioms = modelsZFC
          }
