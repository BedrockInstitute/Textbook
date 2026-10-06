{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K10.LOrdinaryZFC {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import L.Model {ℓ} lem using ( L⊨ZFC )
import K10.LCollection
import Forcing.StrongTheory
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

private module Collection = K10.LCollection {ℓ} lem
private module Actual = Forcing.StrongTheory.FromModel 𝒮ʟ L⊨ZFC (λ x y equal → Σ≡Prop (λ _ → squash₁) equal) (λ x y path → cong fst path) lem Collection.hasCollection

open Actual public using ( modelsZF; modelsZFC; ordinaryZFC; hasChoice )

module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮ʟ ordinaryZFC
module BoundedInduction = Forcing.BoundedInduction.FromZFC 𝒮ʟ ordinaryZFC lem
module Induction = Forcing.OrdinaryInduction.FromZFC 𝒮ʟ ordinaryZFC lem
module Choice = Forcing.OrdinaryChoice.FromZFC 𝒮ʟ ordinaryZFC
module Ordinals = Forcing.OrdinaryOrdinals.FromZFC 𝒮ʟ ordinaryZFC lem
module OrderInduction = Forcing.WellOrderInduction.FromZFC 𝒮ʟ ordinaryZFC lem
module OrderRecursion = Forcing.WellOrderRecursion.FromZFC 𝒮ʟ ordinaryZFC lem
module OrderTypes = Forcing.WellOrderCollapse.FromZFC 𝒮ʟ ordinaryZFC lem
module Functions = Forcing.SetFunctions.FromZFC 𝒮ʟ ordinaryZFC
module Hartogs = Forcing.OrdinaryHartogs.FromZFC 𝒮ʟ ordinaryZFC lem
module Enumerations = Forcing.OrdinalEnumeration.FromZFC 𝒮ʟ ordinaryZFC lem
module WellOrders = Forcing.OrdinaryWellOrder.FromZFC 𝒮ʟ ordinaryZFC lem
module Cardinals = Forcing.OrdinaryCardinals.FromZFC 𝒮ʟ ordinaryZFC lem
module Cantor = Forcing.Cantor.FromZFC 𝒮ʟ ordinaryZFC
module Continuum = Forcing.Continuum.FromZFC 𝒮ʟ ordinaryZFC lem
module Finite = Forcing.OrdinaryFinite.FromZFC 𝒮ʟ ordinaryZFC lem
module PartialFunctions = Forcing.PartialFunctions.FromZFC 𝒮ʟ ordinaryZFC lem
module SubsetOrder = Forcing.SubsetOrder.FromZFC 𝒮ʟ ordinaryZFC
module FiniteFunctionOrder = Forcing.FiniteFunctionOrder.FromZFC 𝒮ʟ ordinaryZFC lem
module Cohen = Forcing.Cohen.FromZFC 𝒮ʟ ordinaryZFC lem
module OmegaCardinal = Forcing.OmegaCardinal.FromZFC 𝒮ʟ ordinaryZFC lem
module Uniformization = Forcing.Uniformization.FromZFC 𝒮ʟ ordinaryZFC
module FiniteAvoidance = Forcing.FiniteAvoidance.FromZFC 𝒮ʟ ordinaryZFC lem
module FiniteDeletion = Forcing.FiniteDeletion.FromZFC 𝒮ʟ ordinaryZFC lem
module FiniteInduction = Forcing.FiniteInduction.FromZFC 𝒮ʟ ordinaryZFC lem
module FiniteUnions = Forcing.FiniteUnions.FromZFC 𝒮ʟ ordinaryZFC lem
module Fibers = Forcing.Fibers.FromZFC 𝒮ʟ ordinaryZFC
module SurjectionBounds = Forcing.SurjectionBounds.FromZFC 𝒮ʟ ordinaryZFC
module UnionBounds = Forcing.UnionBounds.FromZFC 𝒮ʟ ordinaryZFC
module CoverBounds = Forcing.CoverBounds.FromZFC 𝒮ʟ ordinaryZFC
module ProductBounds = Forcing.ProductBounds.FromZFC 𝒮ʟ ordinaryZFC
module FiniteProducts = Forcing.FiniteProducts.FromZFC 𝒮ʟ ordinaryZFC lem
module FiniteInitialOrder = Forcing.FiniteInitialOrder.FromZFC 𝒮ʟ ordinaryZFC lem
module CanonicalPairOrder = Forcing.CanonicalPairOrder.FromZFC 𝒮ʟ ordinaryZFC
module OmegaProducts = Forcing.OmegaProducts.FromZFC 𝒮ʟ ordinaryZFC lem
module CountableBounds = Forcing.CountableBounds.FromZFC 𝒮ʟ ordinaryZFC lem
module PartialFunctionCCC = Forcing.PartialFunctionCCC.FromZFC 𝒮ʟ ordinaryZFC lem
module CohenCCC = Forcing.CohenCCC.FromZFC 𝒮ʟ ordinaryZFC lem
module CohenCoordinates = Forcing.CohenCoordinates.FromZFC 𝒮ʟ ordinaryZFC lem
module CheckForcing = Forcing.CheckForcing.FromZFC 𝒮ʟ ordinaryZFC lem
module GroundEmbedding = Forcing.GroundEmbedding.FromZFC 𝒮ʟ ordinaryZFC lem
module GenericFunction = Forcing.GenericFunction.FromZFC 𝒮ʟ ordinaryZFC lem
module CohenFamily = Forcing.CohenFamily.FromZFC 𝒮ʟ ordinaryZFC lem
