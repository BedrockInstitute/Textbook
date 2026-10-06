{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ; module hPropView )

module K11.LGeneric {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

import K11.LCountableTransitive
import K11.CountablePoset
import K11.LGroundOperations
import K11.GenericBridge
import Forcing.ConditionOrder
import Forcing.Generic
import Forcing.ExtensionTheory
import Forcing.Collection
import Forcing.Choice
import Forcing.Infinity
import Forcing.OrdinaryNaturals
import Forcing.BoundedInduction
import Forcing.OrdinaryInduction
import Forcing.EntryInduction
import Forcing.OrdinaryChoice
import Forcing.OrdinaryOrdinals
import Forcing.WellOrder
import Forcing.WellOrderInduction
import Forcing.WellOrderRecursion
import Forcing.WellOrderCollapse
import Forcing.SetFunctions
import Forcing.OrdinaryHartogs
import Forcing.HartogsSyntax
import Forcing.CardinalSyntax
import Forcing.PowerSyntax
import Forcing.FunctionSyntax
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
import Forcing.OrderTypeSyntax
import Forcing.RecursionSyntax
import Forcing.Coding
import FOL.Semantics
import FOL.ZFModel

open import FOL.Syntax using ( Formula )

module Ground = K11.LCountableTransitive {ℓ} lem

open import FOL.ZFModel Ground.structure using ( ℩; ℩-spec )

module OnCarrier (carrier : Ground.Carrier) where
  module Poset = K11.CountablePoset Ground.structure lem
    Ground.enumeration Ground.covers carrier using ( Condition; module WithOrder )

  module WithOrder
    (order : Poset.Condition → Poset.Condition → hProp (ℓ-suc ℓ))
    (reflexive : (p : Poset.Condition) → ⟨ order p p ⟩)
    (transitive : (p q r : Poset.Condition)
      → ⟨ order p q ⟩ → ⟨ order q r ⟩ → ⟨ order p r ⟩)
    (base : Poset.Condition) where

    module ExtensionFilter = Poset.WithOrder order reflexive transitive base

private module Operations = K11.LGroundOperations {ℓ} lem using ( reflect; realize; extensional; hasEmpty; hasPair; hasUnion; hasSeparation; hasPower; membership-induction; hasCollection; hasWellOrder; hasInfinity )
private module Bridge = K11.GenericBridge Ground.structure lem Ground.enumeration Ground.covers using ( module WithSeparation )
private module Separated = Bridge.WithSeparation Operations.hasSeparation using ( module AtOrder )
private module Quotients = Forcing.ExtensionTheory.WithOperations Ground.structure Operations.reflect Operations.realize Operations.extensional Operations.hasPair Operations.hasSeparation Operations.hasUnion Operations.hasPower Operations.membership-induction Operations.hasCollection Operations.hasInfinity Operations.hasWellOrder using ( module AtGeneric )

module OnPositiveOrder (B R z : Ground.Carrier)
  (order : Forcing.ConditionOrder.ConditionOrder Ground.structure B R z)
  (base : Ground.Carrier) (base-positive : ⟨ Forcing.Generic.Positive Ground.structure B z base ⟩) where

  module Filter = Separated.AtOrder B R z order base base-positive
  open Filter public
    using ( filter; generic; generic-pick; generic-decide; generic-negative; generic-dense; generic-conjunction )

  module Extension where
    open Quotients.AtGeneric lem B R z order filter generic public

  model : ZFStructureₕ (ℓ-suc ℓ)
  model = Extension.structure

  model-extensional : (x y : Extension.Carrier)
    → ((v : Extension.Carrier) → Extension.membership v x ≡ Extension.membership v y)
    → x ≡ y
  model-extensional = Extension.extensional

  module Formulas {κ} (K : Type κ) (ν : K → Extension.ValidName) = Extension.WithConstants K ν

  private module ModelSemantics = FOL.Semantics.At model Extension.Carrier id using ( _⊨_ )
  private module ModelStructure = hPropView model using ( _≈ˢ_ )

  model-empty : isContr (FOL.ZFModel.SetOf model (λ x → ⊥ {ℓ-suc ℓ}))
  model-empty = Extension.hasEmpty

  model-pair : (a b : Extension.Carrier)
    → isContr (FOL.ZFModel.SetOf model
      (λ x → ModelStructure._≈ˢ_ x a ⊔ ModelStructure._≈ˢ_ x b))
  model-pair = Extension.hasPair

  model-union : (a : Extension.Carrier)
    → isContr (FOL.ZFModel.SetOf model
      (λ x → ∃[ y ∶ Extension.Carrier ] Extension.membership y a ⊓ Extension.membership x y))
  model-union = Extension.hasUnion

  model-foundation : (X : Extension.Carrier) → ⟨ ∃[ x ∶ Extension.Carrier ] Extension.membership x X ⟩
    → ⟨ ∃[ x ∶ Extension.Carrier ] Extension.FoundationWitness X x ⟩
  model-foundation = Extension.hasFoundation

  model-collection : Forcing.Collection.HasCollection model
  model-collection = Extension.hasCollection

  model-choice : Forcing.Choice.HasChoice model
  model-choice = Extension.hasChoice

  private module ModelChoice = Forcing.Choice.WithEquality model (λ x y equal → equal) using ( HasUniqueChoice )

  model-choice-unique : ModelChoice.HasUniqueChoice
  model-choice-unique = Extension.hasUniqueChoice

  model-infinity : Forcing.Infinity.HasInfinity model
  model-infinity = Extension.hasInfinity

  model-separation : (a : Extension.Carrier) (φ : Formula Extension.Carrier 1)
    → isContr (FOL.ZFModel.SetOf model
      (λ x → Extension.membership x a ⊓ ModelSemantics._⊨_ (x ∷ []) φ))
  model-separation = Extension.hasSeparation

  model-power : (a : Extension.Carrier)
    → isContr (FOL.ZFModel.SetOf model (λ x → FOL.ZFModel._⊆ˢ_ model x a))
  model-power = Extension.hasPower

  model-point : Extension.Carrier
  model-point = Extension.point (℩ Operations.hasEmpty)
    (λ q hq → subst ⟨_⟩ (℩-spec Operations.hasEmpty q) hq)

  model-zf : Extension.Theory.ModelsZF
  model-zf = Extension.modelsZF

  model-zfc : Extension.Theory.ModelsZFC
  model-zfc = Extension.modelsZFC

  model-ordinary-zfc : Extension.Theory.OrdinaryZFC
  model-ordinary-zfc = Extension.ordinaryZFC

  module Naturals = Forcing.OrdinaryNaturals.FromZFC model model-ordinary-zfc using ( omega-natural; omega-transitive; ω; natural-unique )
  module BoundedInduction = Forcing.BoundedInduction.FromZFC model model-ordinary-zfc lem using ( formula-induction )
  module Induction = Forcing.OrdinaryInduction.FromZFC model model-ordinary-zfc lem using ( membership-induction )
  module Choice = Forcing.OrdinaryChoice.FromZFC model model-ordinary-zfc using ( hasFamilyChoice; hasSelectors )
  module Ordinals = Forcing.OrdinaryOrdinals.FromZFC model model-ordinary-zfc lem using ( member-ordinal; membership-graph; omega-coded-well-order; omega-ordinal )
  module OrderInduction = Forcing.WellOrderInduction.FromZFC model model-ordinary-zfc lem using ( formula-induction )
  module OrderRecursion = Forcing.WellOrderRecursion.FromZFC model model-ordinary-zfc lem using ( module On )
  module OrderTypes = Forcing.WellOrderCollapse.FromZFC model model-ordinary-zfc lem using ( module On )
  module Functions = Forcing.SetFunctions.FromZFC model model-ordinary-zfc
  module Hartogs = Forcing.OrdinaryHartogs.FromZFC model model-ordinary-zfc lem using ( cardinal-above; hartogs; hartogs-cardinal; hartogs-law; not-injection; hartogs-unique )
  module Enumerations = Forcing.OrdinalEnumeration.FromZFC model model-ordinary-zfc lem using ( hasEnumerations )
  module WellOrders = Forcing.OrdinaryWellOrder.FromZFC model model-ordinary-zfc lem using ( hasWellOrder )
  module Cardinals = Forcing.OrdinaryCardinals.FromZFC model model-ordinary-zfc lem using ( hartogs-successor )
  module Cantor = Forcing.Cantor.FromZFC model model-ordinary-zfc using ( no-power-injection; power; power-law )
  module Continuum = Forcing.Continuum.FromZFC model model-ordinary-zfc lem using ( continuum-equivalence )
  module Finite = Forcing.OrdinaryFinite.FromZFC model model-ordinary-zfc lem
  module PartialFunctions = Forcing.PartialFunctions.FromZFC model model-ordinary-zfc lem
  module SubsetOrder = Forcing.SubsetOrder.FromZFC model model-ordinary-zfc
  module FiniteFunctionOrder = Forcing.FiniteFunctionOrder.FromZFC model model-ordinary-zfc lem
  module Cohen = Forcing.Cohen.FromZFC model model-ordinary-zfc lem using ( zero-bit; zero-member; one-bit; bits )
  module OmegaCardinal = Forcing.OmegaCardinal.FromZFC model model-ordinary-zfc lem using ( omega-cardinal )
  module Uniformization = Forcing.Uniformization.FromZFC model model-ordinary-zfc
  module FiniteAvoidance = Forcing.FiniteAvoidance.FromZFC model model-ordinary-zfc lem
  module FiniteDeletion = Forcing.FiniteDeletion.FromZFC model model-ordinary-zfc lem
  module FiniteInduction = Forcing.FiniteInduction.FromZFC model model-ordinary-zfc lem
  module FiniteUnions = Forcing.FiniteUnions.FromZFC model model-ordinary-zfc lem
  module Fibers = Forcing.Fibers.FromZFC model model-ordinary-zfc
  module SurjectionBounds = Forcing.SurjectionBounds.FromZFC model model-ordinary-zfc
  module UnionBounds = Forcing.UnionBounds.FromZFC model model-ordinary-zfc
  module CoverBounds = Forcing.CoverBounds.FromZFC model model-ordinary-zfc
  module ProductBounds = Forcing.ProductBounds.FromZFC model model-ordinary-zfc
  module FiniteProducts = Forcing.FiniteProducts.FromZFC model model-ordinary-zfc lem using ( module OnNaturals; cartesian )
  module FiniteInitialOrder = Forcing.FiniteInitialOrder.FromZFC model model-ordinary-zfc lem
  module CanonicalPairOrder = Forcing.CanonicalPairOrder.FromZFC model model-ordinary-zfc
  module OmegaProducts = Forcing.OmegaProducts.FromZFC model model-ordinary-zfc lem using ( cartesian; module OnNaturals )
  module CountableBounds = Forcing.CountableBounds.FromZFC model model-ordinary-zfc lem using ( module OnNaturals; cartesian; union )
  module PartialFunctionCCC = Forcing.PartialFunctionCCC.FromZFC model model-ordinary-zfc lem
  module CohenCCC = Forcing.CohenCCC.FromZFC model model-ordinary-zfc lem
  module CohenCoordinates = Forcing.CohenCoordinates.FromZFC model model-ordinary-zfc lem using ( module OnCardinal )

  model-subset-choice : Forcing.OrdinaryChoice.HasSelectors model
  model-subset-choice = Choice.hasSelectors

  model-family-choice : Forcing.OrdinaryChoice.HasFamilyChoice model
  model-family-choice = Choice.hasFamilyChoice

  model-well-order : Forcing.WellOrder.HasWellOrder model
  model-well-order = WellOrders.hasWellOrder

  model-ordinal-enumeration : Forcing.OrdinalEnumeration.HasEnumerations model
  model-ordinal-enumeration = Enumerations.hasEnumerations

  model-hartogs : Extension.Carrier → Extension.Carrier
  model-hartogs = Hartogs.hartogs

  model-hartogs-law : (A : Extension.Carrier) → ⟨ Forcing.HartogsSyntax.Hartogs model (model-hartogs A) A ⟩
  model-hartogs-law = Hartogs.hartogs-law

  model-hartogs-no-injection : (A : Extension.Carrier)
    → ⟨ Forcing.FunctionSyntax.CardinalLE model (model-hartogs A) A ⇒ ⊥ {ℓ-suc ℓ} ⟩
  model-hartogs-no-injection A = Hartogs.not-injection (model-hartogs A) A (model-hartogs-law A)

  model-membership-induction : Forcing.EntryInduction.MembershipInduction model
  model-membership-induction = Induction.membership-induction

  model-omega : Extension.Carrier
  model-omega = Naturals.ω

  model-omega-natural : ⟨ Forcing.OrdinaryNaturals.NaturalNumbers model model-omega ⟩
  model-omega-natural = Naturals.omega-natural

  model-omega-ordinal : ⟨ Forcing.OrdinaryOrdinals.Ordinal model model-omega ⟩
  model-omega-ordinal = Ordinals.omega-ordinal

  model-omega-cardinal : ⟨ Forcing.CardinalSyntax.Cardinal model model-omega ⟩
  model-omega-cardinal = OmegaCardinal.omega-cardinal

  model-omega-square-bound : ⟨ Forcing.FunctionSyntax.CardinalLE model
    (OmegaProducts.cartesian model-omega model-omega) model-omega ⟩
  model-omega-square-bound = OmegaProducts.OnNaturals.omega-square-bound model-omega model-omega-natural

  model-countable-product-bound : (X Y : Extension.Carrier)
    → ⟨ Forcing.FunctionSyntax.CardinalLE model X model-omega ⟩
    → ⟨ Forcing.FunctionSyntax.CardinalLE model Y model-omega ⟩
    → ⟨ Forcing.FunctionSyntax.CardinalLE model (OmegaProducts.cartesian X Y) model-omega ⟩
  model-countable-product-bound = OmegaProducts.OnNaturals.countable-product-bound model-omega model-omega-natural

  model-first-hartogs : Extension.Carrier
  model-first-hartogs = model-hartogs model-omega

  model-first-hartogs-cardinal : ⟨ Forcing.CardinalSyntax.Cardinal model model-first-hartogs ⟩
  model-first-hartogs-cardinal = Hartogs.hartogs-cardinal model-first-hartogs model-omega (model-hartogs-law model-omega)

  model-second-hartogs : Extension.Carrier
  model-second-hartogs = model-hartogs model-first-hartogs

  model-second-hartogs-cardinal : ⟨ Forcing.CardinalSyntax.Cardinal model model-second-hartogs ⟩
  model-second-hartogs-cardinal = Hartogs.hartogs-cardinal model-second-hartogs model-first-hartogs (model-hartogs-law model-first-hartogs)

  model-first-hartogs-successor : ⟨ Forcing.CardinalSyntax.SuccessorCardinal model model-first-hartogs model-omega ⟩
  model-first-hartogs-successor = Cardinals.hartogs-successor model-omega model-omega-ordinal

  model-second-hartogs-successor : ⟨ Forcing.CardinalSyntax.SuccessorCardinal model model-second-hartogs model-first-hartogs ⟩
  model-second-hartogs-successor = Cardinals.hartogs-successor model-first-hartogs (fst model-first-hartogs-cardinal)

  model-first-hartogs-small : (α : Extension.Carrier) → ⟨ Extension.membership α model-first-hartogs ⟩
    → ⟨ Forcing.FunctionSyntax.CardinalLE model α model-omega ⟩
  model-first-hartogs-small α member = fst (snd (model-hartogs-law model-omega) α
    (Ordinals.member-ordinal model-first-hartogs α (fst model-first-hartogs-cardinal) member)) member

  model-real-set : Extension.Carrier
  model-real-set = Cantor.power model-omega

  model-real-set-power : ⟨ Forcing.PowerSyntax.Power model model-real-set model-omega ⟩
  model-real-set-power = Cantor.power-law model-omega

  model-real-set-not-countable : ⟨ Forcing.FunctionSyntax.CardinalLE model model-real-set model-omega ⇒ ⊥ {ℓ-suc ℓ} ⟩
  model-real-set-not-countable = Cantor.no-power-injection model-omega model-real-set model-real-set-power

  model-continuum-equivalence : Forcing.Continuum.Continuum model ≡ Forcing.Continuum.HartogsContinuum model
  model-continuum-equivalence = Continuum.continuum-equivalence

  model-hartogs-bounds : ⟨ Extension.membership model-omega model-first-hartogs
    ⊓ Extension.membership model-first-hartogs model-second-hartogs ⟩
  model-hartogs-bounds = fst (Hartogs.cardinal-above model-omega model-omega-ordinal) ,
    fst (Hartogs.cardinal-above model-first-hartogs (fst model-first-hartogs-cardinal))

  model-omega-order : Extension.Carrier
  model-omega-order = Ordinals.membership-graph model-omega

  model-omega-well-order : ⟨ Forcing.WellOrder.WellOrder model model-omega model-omega-order ⟩
  model-omega-well-order = Ordinals.omega-coded-well-order

  model-omega-order-induction : (φ : Formula Extension.Carrier 1)
    → ((t : Extension.Carrier) → ⟨ Extension.membership t model-omega ⟩
      → ((a : Extension.Carrier) → ⟨ Extension.membership a model-omega ⟩
        → ⟨ Forcing.Coding.Entry model a t model-omega-order ⟩
        → ⟨ ModelSemantics._⊨_ (a ∷ []) φ ⟩)
      → ⟨ ModelSemantics._⊨_ (t ∷ []) φ ⟩)
    → (t : Extension.Carrier) → ⟨ Extension.membership t model-omega ⟩
      → ⟨ ModelSemantics._⊨_ (t ∷ []) φ ⟩
  model-omega-order-induction = OrderInduction.formula-induction model-omega model-omega-order model-omega-well-order

  module OmegaRecursionSyntax = Forcing.RecursionSyntax.WithRelation model
    (Forcing.WellOrderRecursion.predecessorFormula model model-omega model-omega-order) using ( Graph; Operator )

  model-omega-recursion : (φ : Formula Extension.Carrier 3)
    → OmegaRecursionSyntax.Operator model-omega φ
    → ⟨ ∃[ F ∶ Extension.Carrier ] OmegaRecursionSyntax.Graph model-omega φ F
      ⊓ Forcing.RecursionSyntax.Coverage model F model-omega ⟩
  model-omega-recursion φ operator = OrderRecursion.On.complete
    model-omega model-omega-order model-omega-well-order φ operator

  model-omega-order-type : ⟨ ∃[ A ∶ Extension.Carrier ]
    Forcing.OrderTypeSyntax.OrderType model model-omega model-omega-order A ⟩
  model-omega-order-type = OrderTypes.On.hasOrderType model-omega model-omega-order model-omega-well-order

  model-natural-membership-induction : (φ : Formula Extension.Carrier 1)
    → ((t : Extension.Carrier) → ⟨ Extension.membership t model-omega ⟩
      → ((a : Extension.Carrier) → ⟨ Extension.membership a t ⟩
        → ⟨ ModelSemantics._⊨_ (a ∷ []) φ ⟩)
      → ⟨ ModelSemantics._⊨_ (t ∷ []) φ ⟩)
    → (t : Extension.Carrier) → ⟨ Extension.membership t model-omega ⟩
      → ⟨ ModelSemantics._⊨_ (t ∷ []) φ ⟩
  model-natural-membership-induction = BoundedInduction.formula-induction model-omega Naturals.omega-transitive
