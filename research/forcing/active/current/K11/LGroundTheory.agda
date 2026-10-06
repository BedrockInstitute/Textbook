{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K11.LGroundTheory {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import Forcing.AxiomSyntax using ( zfSentence; zfcSentence )
open import FOL.ZFStructure using ( module hPropStructure )
open import L.Constructible {ℓ} using ( 𝒮ʟ )
import FOL.Semantics
import FOL.ZFModel
import Forcing.OrdinaryTheory
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.BoundedInduction
import Forcing.OrdinaryInduction
import Forcing.OrdinaryChoice
import Forcing.OrdinaryOrdinals
import Forcing.WellOrderInduction
import Forcing.WellOrderRecursion
import Forcing.WellOrderCollapse
import Forcing.SetFunctions
import Forcing.OrdinaryHartogs
import Forcing.OrdinalEnumeration
import Forcing.OrdinaryWellOrder
import Forcing.OrdinaryCardinals
import Forcing.Cantor
import Forcing.Continuum
import Forcing.OrdinaryFinite
import Forcing.PartialFunctions
import Forcing.SubsetOrder
import Forcing.FiniteFunctionOrder
import Forcing.Cohen
import Forcing.OmegaCardinal
import Forcing.Uniformization
import Forcing.FiniteAvoidance
import Forcing.FiniteDeletion
import Forcing.FiniteInduction
import Forcing.FiniteUnions
import Forcing.Fibers
import Forcing.SurjectionBounds
import Forcing.UnionBounds
import Forcing.CoverBounds
import Forcing.ProductBounds
import Forcing.FiniteProducts
import Forcing.FiniteInitialOrder
import Forcing.CanonicalPairOrder
import Forcing.OmegaProducts
import Forcing.CountableBounds
import Forcing.PartialFunctionCCC
import Forcing.CohenCCC
import Forcing.CohenCoordinates
import Forcing.CheckForcing
import Forcing.GroundEmbedding
import Forcing.GenericFunction
import Forcing.CohenFamily
import K10.LOrdinaryZFC
import K11.LCountableTransitive

module Ground = K11.LCountableTransitive {ℓ} lem
module Theory = Forcing.OrdinaryTheory Ground.structure
private module ActualL = K10.LOrdinaryZFC {ℓ} lem

open hPropStructure Ground.structure

reflect : (a b : S) → ⟨ a ≈ˢ b ⟩ → a ≡ b
reflect a b = Σ≡Prop (λ x → ⟨ x ∈ Ground.ground ⟩isProp)
  where
  open import Cubical.HITs.CumulativeHierarchy.Base using ( _∈_ )

realize : (a b : S) → a ≡ b → ⟨ a ≈ˢ b ⟩
realize a b = cong fst

modelsZF : Theory.ModelsZF
modelsZF axiom = Ground.At.transfer ⊥₀ ⊥₀-rec (zfSentence axiom) []
  (subst (λ ι → ⟨ FOL.Semantics.At._⊨_ 𝒮ʟ ⊥₀ ι [] (zfSentence axiom) ⟩)
    (sym (funExt (λ ()))) (ActualL.modelsZF axiom))

modelsZFC : Theory.ModelsZFC
modelsZFC axiom = Ground.At.transfer ⊥₀ ⊥₀-rec (zfcSentence axiom) []
  (subst (λ ι → ⟨ FOL.Semantics.At._⊨_ 𝒮ʟ ⊥₀ ι [] (zfcSentence axiom) ⟩)
    (sym (funExt (λ ()))) (ActualL.modelsZFC axiom))

module Operations = Forcing.OrdinaryOperations.FromTheory Ground.structure reflect modelsZF

abstract
  ordinaryZFC : Theory.OrdinaryZFC
  ordinaryZFC = record
    { point = FOL.ZFModel.℩ Ground.structure Operations.hasEmpty
    ; equality-reflects = reflect
    ; equality-realizes = realize
    ; axioms = modelsZFC
    }

module Naturals = Forcing.OrdinaryNaturals.FromZFC Ground.structure ordinaryZFC
module BoundedInduction = Forcing.BoundedInduction.FromZFC Ground.structure ordinaryZFC lem
module Induction = Forcing.OrdinaryInduction.FromZFC Ground.structure ordinaryZFC lem
module Choice = Forcing.OrdinaryChoice.FromZFC Ground.structure ordinaryZFC
module Ordinals = Forcing.OrdinaryOrdinals.FromZFC Ground.structure ordinaryZFC lem
module OrderInduction = Forcing.WellOrderInduction.FromZFC Ground.structure ordinaryZFC lem
module OrderRecursion = Forcing.WellOrderRecursion.FromZFC Ground.structure ordinaryZFC lem
module OrderTypes = Forcing.WellOrderCollapse.FromZFC Ground.structure ordinaryZFC lem
module Functions = Forcing.SetFunctions.FromZFC Ground.structure ordinaryZFC
module Hartogs = Forcing.OrdinaryHartogs.FromZFC Ground.structure ordinaryZFC lem
module Enumerations = Forcing.OrdinalEnumeration.FromZFC Ground.structure ordinaryZFC lem
module WellOrders = Forcing.OrdinaryWellOrder.FromZFC Ground.structure ordinaryZFC lem
module Cardinals = Forcing.OrdinaryCardinals.FromZFC Ground.structure ordinaryZFC lem
module Cantor = Forcing.Cantor.FromZFC Ground.structure ordinaryZFC
module Continuum = Forcing.Continuum.FromZFC Ground.structure ordinaryZFC lem
module Finite = Forcing.OrdinaryFinite.FromZFC Ground.structure ordinaryZFC lem
module PartialFunctions = Forcing.PartialFunctions.FromZFC Ground.structure ordinaryZFC lem
module SubsetOrder = Forcing.SubsetOrder.FromZFC Ground.structure ordinaryZFC
module FiniteFunctionOrder = Forcing.FiniteFunctionOrder.FromZFC Ground.structure ordinaryZFC lem
module Cohen = Forcing.Cohen.FromZFC Ground.structure ordinaryZFC lem
module OmegaCardinal = Forcing.OmegaCardinal.FromZFC Ground.structure ordinaryZFC lem
module Uniformization = Forcing.Uniformization.FromZFC Ground.structure ordinaryZFC
module FiniteAvoidance = Forcing.FiniteAvoidance.FromZFC Ground.structure ordinaryZFC lem
module FiniteDeletion = Forcing.FiniteDeletion.FromZFC Ground.structure ordinaryZFC lem
module FiniteInduction = Forcing.FiniteInduction.FromZFC Ground.structure ordinaryZFC lem
module FiniteUnions = Forcing.FiniteUnions.FromZFC Ground.structure ordinaryZFC lem
module Fibers = Forcing.Fibers.FromZFC Ground.structure ordinaryZFC
module SurjectionBounds = Forcing.SurjectionBounds.FromZFC Ground.structure ordinaryZFC
module UnionBounds = Forcing.UnionBounds.FromZFC Ground.structure ordinaryZFC
module CoverBounds = Forcing.CoverBounds.FromZFC Ground.structure ordinaryZFC
module ProductBounds = Forcing.ProductBounds.FromZFC Ground.structure ordinaryZFC
module FiniteProducts = Forcing.FiniteProducts.FromZFC Ground.structure ordinaryZFC lem
module FiniteInitialOrder = Forcing.FiniteInitialOrder.FromZFC Ground.structure ordinaryZFC lem
module CanonicalPairOrder = Forcing.CanonicalPairOrder.FromZFC Ground.structure ordinaryZFC
module OmegaProducts = Forcing.OmegaProducts.FromZFC Ground.structure ordinaryZFC lem
module CountableBounds = Forcing.CountableBounds.FromZFC Ground.structure ordinaryZFC lem
module PartialFunctionCCC = Forcing.PartialFunctionCCC.FromZFC Ground.structure ordinaryZFC lem
module CohenCCC = Forcing.CohenCCC.FromZFC Ground.structure ordinaryZFC lem
module CohenCoordinates = Forcing.CohenCoordinates.FromZFC Ground.structure ordinaryZFC lem
module CheckForcing = Forcing.CheckForcing.FromZFC Ground.structure ordinaryZFC lem
module GroundEmbedding = Forcing.GroundEmbedding.FromZFC Ground.structure ordinaryZFC lem
module GenericFunction = Forcing.GenericFunction.FromZFC Ground.structure ordinaryZFC lem
module CohenFamily = Forcing.CohenFamily.FromZFC Ground.structure ordinaryZFC lem
