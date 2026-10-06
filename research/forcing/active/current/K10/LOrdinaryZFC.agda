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

private module Collection = K10.LCollection {ℓ} lem using ( hasCollection )
private module Actual = Forcing.StrongTheory.FromModel 𝒮ʟ L⊨ZFC (λ x y equal → Σ≡Prop (λ _ → squash₁) equal) (λ x y path → cong fst path) lem Collection.hasCollection using ( hasChoice; modelsZF; modelsZFC; ordinaryZFC )

open Actual public using ( modelsZF; modelsZFC; ordinaryZFC; hasChoice )

module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮ʟ ordinaryZFC using ( omega-natural; omega-transitive; ω; natural-unique )
module BoundedInduction = Forcing.BoundedInduction.FromZFC 𝒮ʟ ordinaryZFC lem using ( formula-induction )
module Induction = Forcing.OrdinaryInduction.FromZFC 𝒮ʟ ordinaryZFC lem using ( membership-induction )
module Choice = Forcing.OrdinaryChoice.FromZFC 𝒮ʟ ordinaryZFC using ( hasFamilyChoice; hasSelectors )
module Ordinals = Forcing.OrdinaryOrdinals.FromZFC 𝒮ʟ ordinaryZFC lem using ( member-ordinal; membership-graph; omega-coded-well-order; omega-ordinal )
module OrderInduction = Forcing.WellOrderInduction.FromZFC 𝒮ʟ ordinaryZFC lem using ( formula-induction )
module OrderRecursion = Forcing.WellOrderRecursion.FromZFC 𝒮ʟ ordinaryZFC lem using ( module On )
module OrderTypes = Forcing.WellOrderCollapse.FromZFC 𝒮ʟ ordinaryZFC lem using ( module On )
module Functions = Forcing.SetFunctions.FromZFC 𝒮ʟ ordinaryZFC
module Hartogs = Forcing.OrdinaryHartogs.FromZFC 𝒮ʟ ordinaryZFC lem using ( cardinal-above; hartogs; hartogs-cardinal; hartogs-law; not-injection; hartogs-unique )
module Enumerations = Forcing.OrdinalEnumeration.FromZFC 𝒮ʟ ordinaryZFC lem using ( hasEnumerations )
module WellOrders = Forcing.OrdinaryWellOrder.FromZFC 𝒮ʟ ordinaryZFC lem using ( hasWellOrder )
module Cardinals = Forcing.OrdinaryCardinals.FromZFC 𝒮ʟ ordinaryZFC lem using ( hartogs-successor )
module Cantor = Forcing.Cantor.FromZFC 𝒮ʟ ordinaryZFC using ( no-power-injection; power; power-law )
module Continuum = Forcing.Continuum.FromZFC 𝒮ʟ ordinaryZFC lem using ( continuum-equivalence )
module Finite = Forcing.OrdinaryFinite.FromZFC 𝒮ʟ ordinaryZFC lem
module Cohen = Forcing.Cohen.FromZFC 𝒮ʟ ordinaryZFC lem using ( zero-bit; zero-member; one-bit; bits )
module OmegaCardinal = Forcing.OmegaCardinal.FromZFC 𝒮ʟ ordinaryZFC lem using ( omega-cardinal )
module FiniteProducts = Forcing.FiniteProducts.FromZFC 𝒮ʟ ordinaryZFC lem using ( module OnNaturals; cartesian )
module OmegaProducts = Forcing.OmegaProducts.FromZFC 𝒮ʟ ordinaryZFC lem using ( cartesian; module OnNaturals )
module CountableBounds = Forcing.CountableBounds.FromZFC 𝒮ʟ ordinaryZFC lem using ( module OnNaturals; cartesian; union )
module CohenCCC = Forcing.CohenCCC.FromZFC 𝒮ʟ ordinaryZFC lem using ( module OnCardinal )
module CohenCoordinates = Forcing.CohenCoordinates.FromZFC 𝒮ʟ ordinaryZFC lem using ( module OnCardinal )
module CohenFamily = Forcing.CohenFamily.FromZFC 𝒮ʟ ordinaryZFC lem using ( module OnCardinal )
