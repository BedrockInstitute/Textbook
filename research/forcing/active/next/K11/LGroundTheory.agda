{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )

module K11.LGroundTheory {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import FOL.ZFStructure using ( ZFStructure; stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import Forcing.AxiomSyntax using ( zfSentence; zfcSentence )
open import V.Hierarchy {ℓ} using ( _∈_ )
open import V.Description using ( ≈→; ≈← )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̄ʟ )
import FOL.Semantics
import FOL.ZFModel
import Forcing.OrdinaryTheory
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryInduction
import Forcing.OrdinaryHartogs
import Forcing.OrdinaryWellOrder
import Forcing.Cohen
import Forcing.OmegaCardinal
import Forcing.FiniteProducts
import Forcing.CountableBounds
import Forcing.CohenCCC
import Forcing.CohenCoordinates
import Forcing.CohenFamily
import K10.LOrdinaryZFC
import K11.LCountableTransitive

module Ground = K11.LCountableTransitive {ℓ} ds Ω♯r
module Theory = Forcing.OrdinaryTheory Ground.structure using ( ModelsZF; ModelsZFC; OrdinaryZFC )
private module ActualL = K10.LOrdinaryZFC {ℓ} ds Ω♯r using ( modelsZF; modelsZFC )
private module SemL = FOL.Semantics 𝒮̄ʟ (stableTruth _) using ( module At )

open ZFStructure Ground.structure using ( S; _≈ˢ_ )

reflect : (a b : S) → ⟨ a ≈ˢ b ⟩♯ → a ≡ b
reflect a b e = Σ≡Prop (λ x → snd (fst (x ∈ Ground.ground))) (≈→ e)

realize : (a b : S) → a ≡ b → ⟨ a ≈ˢ b ⟩♯
realize a b e = ≈← (cong fst e)

modelsZF : Theory.ModelsZF
modelsZF axiom = Ground.At.transfer ⊥₀ ⊥₀-rec (zfSentence axiom) []
  (subst (λ ι → ⟨ SemL.At._⊨_ ⊥₀ ι [] (zfSentence axiom) ⟩♯) (funExt (λ ())) (ActualL.modelsZF axiom))

modelsZFC : Theory.ModelsZFC
modelsZFC axiom = Ground.At.transfer ⊥₀ ⊥₀-rec (zfcSentence axiom) []
  (subst (λ ι → ⟨ SemL.At._⊨_ ⊥₀ ι [] (zfcSentence axiom) ⟩♯) (funExt (λ ())) (ActualL.modelsZFC axiom))

module Operations = Forcing.OrdinaryOperations.FromTheory Ground.structure reflect modelsZF Ground.describes using ( extensional; hasEmpty; hasPair; hasUnion; hasSeparation; hasPower; hasCollection; hasReplacement; hasInfinity )

abstract
  ordinaryZFC : Theory.OrdinaryZFC
  ordinaryZFC = record
    { point = FOL.ZFModel.℩ Ground.structure stableTruth Operations.hasEmpty
    ; equality-reflects = reflect
    ; equality-realizes = realize
    ; axioms = modelsZFC
    }

module Naturals = Forcing.OrdinaryNaturals.FromZFC Ground.structure ordinaryZFC Ground.describes using ( omega-natural; omega-transitive; ω; natural-unique )
module Induction = Forcing.OrdinaryInduction.FromZFC Ground.structure ordinaryZFC Ground.describes using ( membership-induction )
module Hartogs = Forcing.OrdinaryHartogs.FromZFC Ground.structure ordinaryZFC Ground.describes using ( cardinal-above; hartogs; hartogs-cardinal; hartogs-law; not-injection; hartogs-unique )
module WellOrders = Forcing.OrdinaryWellOrder.FromZFC Ground.structure ordinaryZFC Ground.describes using ( hasWellOrder )
module Cohen = Forcing.Cohen.FromZFC Ground.structure ordinaryZFC Ground.describes using ( zero-bit; zero-member; one-bit; bits )
module OmegaCardinal = Forcing.OmegaCardinal.FromZFC Ground.structure ordinaryZFC Ground.describes using ( omega-cardinal )
module FiniteProducts = Forcing.FiniteProducts.FromZFC Ground.structure ordinaryZFC Ground.describes using ( module OnNaturals; cartesian )
module CountableBounds = Forcing.CountableBounds.FromZFC Ground.structure ordinaryZFC Ground.describes using ( module OnNaturals; cartesian; union )
module CohenCCC = Forcing.CohenCCC.FromZFC Ground.structure ordinaryZFC Ground.describes using ( module OnCardinal )
module CohenCoordinates = Forcing.CohenCoordinates.FromZFC Ground.structure ordinaryZFC Ground.describes using ( module OnCardinal )
module CohenFamily = Forcing.CohenFamily.FromZFC Ground.structure ordinaryZFC Ground.describes using ( module OnCardinal )
