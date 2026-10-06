{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K11.LCohen {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ; module hPropView )
import FOL.Semantics
import Forcing.OrdinaryTheory
import Forcing.FiniteFunctionOrder
import Forcing.Coding
import Forcing.CardinalSyntax
import Forcing.FunctionSyntax
import Forcing.PowerSyntax
import Forcing.OrdinaryNaturals
import Forcing.HartogsSyntax
import Forcing.HartogsTransport
import Forcing.OrdinarySemanticInvariants
import Forcing.OrdinaryModelTransport
import Forcing.Continuum
import Forcing.CohenNotCH
import Forcing.QuotientPresentation
import Forcing.CohenCoordinates
import Forcing.ChainCondition
import Forcing.PartialFunctions
import Forcing.AtomicSyntax
import K11.LGroundTheory
import K11.LGeneric

module Theory = K11.LGroundTheory {ℓ} lem using ( ordinaryZFC; module Cohen; module CohenCCC; module CohenCoordinates; module CohenFamily; module CountableBounds; module FiniteProducts; module Ground; module Hartogs; module Naturals; module OmegaCardinal )
module Ground = Theory.Ground
open hPropView Ground.structure

abstract
  first-hartogs : S
  first-hartogs = Theory.Hartogs.hartogs Theory.Naturals.ω

  first-hartogs-reading : first-hartogs ≡ Theory.Hartogs.hartogs Theory.Naturals.ω
  first-hartogs-reading = refl

  second-hartogs : S
  second-hartogs = Theory.Hartogs.hartogs first-hartogs

  second-hartogs-reading : second-hartogs ≡ Theory.Hartogs.hartogs first-hartogs
  second-hartogs-reading = refl

module FamilyCardinal = Theory.CohenFamily.OnCardinal second-hartogs using ( module AtGeneric; module Cohen )
module Cohen = FamilyCardinal.Cohen using ( base; base-positive; carrier; common-extension; coordinate; coordinate-member; coordinates; order; relation; module AtGeneric )
module Generic = K11.LGeneric.OnPositiveOrder {ℓ} lem
  Cohen.carrier Cohen.relation Cohen.carrier Cohen.order Cohen.base Cohen.base-positive using ( filter; generic; model; model-first-hartogs; model-hartogs-law; model-omega; model-omega-natural; model-ordinary-zfc; model-second-hartogs; module Extension; module Hartogs; module Naturals )
module Coordinates = Cohen.AtGeneric Generic.filter Generic.generic using ( coordinate-value; unique-value )
module Rows = Theory.CohenCoordinates.OnCardinal second-hartogs using ( module AtGeneric )
module Splitting = Rows.AtGeneric Generic.filter Generic.generic using ( rows-split )
module Family = FamilyCardinal.AtGeneric Generic.filter Generic.generic using ( embedded-omega-natural; generic-function; ground-membership; injection; power-law; module Extension; module Family; module Function; module Ground )
private module NonCH = Forcing.CohenNotCH.FromZFC Ground.structure Theory.ordinaryZFC lem using ( first-hartogs; second-hartogs; module OnCardinal )
private module Conclusion = NonCH.OnCardinal.AtGeneric second-hartogs Generic.filter Generic.generic using ( embedded-first-hartogs; embedded-second-hartogs; not-continuum-sentence; module Extension )

private
  canonical-second-reading : second-hartogs ≡ NonCH.second-hartogs
  canonical-second-reading = second-hartogs-reading ∙ cong Theory.Hartogs.hartogs first-hartogs-reading

ground-omega-cardinal : ⟨ Forcing.CardinalSyntax.Cardinal Ground.structure Theory.Naturals.ω ⟩
ground-omega-cardinal = Theory.OmegaCardinal.omega-cardinal

open Generic public using ( model; model-ordinary-zfc )

private module Presentation = Forcing.QuotientPresentation model Generic.Extension.ValidName Generic.Extension.value Generic.Extension.representative using ( module Along )
private module Agreement = Presentation.Along Family.Extension.membership (λ s t → Generic.Extension.value-membership s t ∙ sym (Family.Extension.value-membership s t)) using ( agreement )
module Invariants = Forcing.OrdinarySemanticInvariants Family.Extension.structure model (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl) (λ _ _ → refl) (λ a b → sym (Agreement.agreement a b)) using ( natural; hartogs; power; function; injective )
module Transfer = Forcing.OrdinaryModelTransport Conclusion.Extension.structure model (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl) (λ _ _ → refl) (λ a b → sym (Agreement.agreement a b)) using ( pure-sentence-agreement; TargetSentence )
private module FamilyTransport = Forcing.HartogsTransport Family.Extension.structure using ( along )
private module ModelTransport = Forcing.HartogsTransport model using ( along )

generic-coordinate : (i n : S) → ⟨ i ∈ˢ second-hartogs ⟩ → ⟨ n ∈ˢ Theory.Naturals.ω ⟩
  → ⟨ ∃[ p ∶ S ] Generic.filter p ⊓ Forcing.FiniteFunctionOrder.Covered Ground.structure (Cohen.coordinate i n) p ⟩
generic-coordinate i n hi hn = Coordinates.coordinate-value (Cohen.coordinate i n) Theory.Cohen.zero-bit
  (Cohen.coordinate-member i n hi hn) Theory.Cohen.zero-member

generic-coordinate-unique : (p q i n y t : S) → ⟨ Generic.filter p ⟩ → ⟨ Generic.filter q ⟩
  → ⟨ Forcing.Coding.Entry Ground.structure (Cohen.coordinate i n) y p ⟩
  → ⟨ Forcing.Coding.Entry Ground.structure (Cohen.coordinate i n) t q ⟩ → ⟨ y ≈ˢ t ⟩
generic-coordinate-unique p q i n y t = Coordinates.unique-value p q (Cohen.coordinate i n) y t

generic-rows-split : (i j : S) → ⟨ i ∈ˢ second-hartogs ⟩ → ⟨ j ∈ˢ second-hartogs ⟩
  → ⟨ (i ≈ˢ j) ⇒ ⊥ {ℓ-suc ℓ} ⟩
  → ⟨ ∃[ p ∶ S ] Generic.filter p ⊓ Forcing.CohenCoordinates.Split Ground.structure
    Theory.Naturals.ω i j Theory.Cohen.zero-bit Theory.Cohen.one-bit p ⟩
generic-rows-split = Splitting.rows-split

ground-common-extension : (p q : S) → ⟨ p ∈ˢ Cohen.carrier ⟩ → ⟨ q ∈ˢ Cohen.carrier ⟩
  → ⟨ Forcing.PartialFunctions.Agree Ground.structure p q ⟩
  → ⟨ ∃[ r ∶ S ] Forcing.AtomicSyntax.Below Ground.structure Cohen.carrier Cohen.relation Cohen.carrier r p
    ⊓ Forcing.AtomicSyntax.Below Ground.structure Cohen.carrier Cohen.relation Cohen.carrier r q ⟩
ground-common-extension = Cohen.common-extension

private module GroundFiniteProducts = Theory.FiniteProducts.OnNaturals Theory.Naturals.ω Theory.Naturals.omega-natural using ( finite-square-bound )

ground-finite-square-bound : (n : S) → ⟨ n ∈ˢ Theory.Naturals.ω ⟩
  → ⟨ ∃[ m ∶ S ] (m ∈ˢ Theory.Naturals.ω) ⊓ Forcing.FunctionSyntax.CardinalLE Ground.structure
    (Theory.FiniteProducts.cartesian n n) m ⟩
ground-finite-square-bound = GroundFiniteProducts.finite-square-bound

module Countable = Theory.CountableBounds.OnNaturals Theory.Naturals.ω Theory.Naturals.omega-natural using ( countable-product-bound; countable-union-bound; omega-square-bound )

ground-omega-square-bound : ⟨ Forcing.FunctionSyntax.CardinalLE Ground.structure
  (Theory.CountableBounds.cartesian Theory.Naturals.ω Theory.Naturals.ω) Theory.Naturals.ω ⟩
ground-omega-square-bound = Countable.omega-square-bound

ground-countable-product-bound : (X Y : S)
  → ⟨ Forcing.FunctionSyntax.CardinalLE Ground.structure X Theory.Naturals.ω ⟩
  → ⟨ Forcing.FunctionSyntax.CardinalLE Ground.structure Y Theory.Naturals.ω ⟩
  → ⟨ Forcing.FunctionSyntax.CardinalLE Ground.structure (Theory.CountableBounds.cartesian X Y) Theory.Naturals.ω ⟩
ground-countable-product-bound = Countable.countable-product-bound

ground-countable-union-bound : (A : S)
  → ⟨ Forcing.FunctionSyntax.CardinalLE Ground.structure A Theory.Naturals.ω ⟩
  → ((T : S) → ⟨ T ∈ˢ A ⟩ → ⟨ Forcing.FunctionSyntax.CardinalLE Ground.structure T Theory.Naturals.ω ⟩)
  → ⟨ Forcing.FunctionSyntax.CardinalLE Ground.structure (Theory.CountableBounds.union A) Theory.Naturals.ω ⟩
ground-countable-union-bound = Countable.countable-union-bound

ground-cohen-ccc : ⟨ Forcing.ChainCondition.CountableChainCondition Ground.structure
  Theory.Naturals.ω Cohen.carrier Cohen.relation Cohen.carrier ⟩
ground-cohen-ccc = Theory.CohenCCC.OnCardinal.countable-chain-condition second-hartogs

open Family.Ground public using () renaming ( embed to ground-embed )

ground-embed-injective : (a b : S) → ground-embed a ≡ ground-embed b → a ≡ b
ground-embed-injective = Family.Ground.injective

ground-embed-membership : (a b : S)
  → Generic.Extension.membership (ground-embed a) (ground-embed b) ≡ (a ∈ˢ b)
ground-embed-membership a b = Agreement.agreement (ground-embed a) (ground-embed b) ∙ Family.ground-membership a b

open Family.Function public using () renaming ( graph to generic-function-graph )
open Family.Family public using () renaming ( power to cohen-family-power; graph to cohen-family-graph )

GenericFunction CohenRealFamilyInjection EmbeddedOmegaNatural CohenRealFamilyPower : Type (ℓ-suc ℓ)
GenericFunction = ⟨ Forcing.FunctionSyntax.Function model
  (ground-embed Cohen.coordinates) (ground-embed Theory.Cohen.bits) generic-function-graph ⟩
CohenRealFamilyInjection = ⟨ Forcing.FunctionSyntax.Injection model
  (ground-embed second-hartogs) cohen-family-power cohen-family-graph ⟩
EmbeddedOmegaNatural = ⟨ Forcing.OrdinaryNaturals.NaturalNumbers model (ground-embed Theory.Naturals.ω) ⟩
CohenRealFamilyPower = ⟨ Forcing.PowerSyntax.Power model cohen-family-power (ground-embed Theory.Naturals.ω) ⟩

EmbeddedFirstHartogs EmbeddedSecondHartogs ModelNotContinuum : Type (ℓ-suc ℓ)
EmbeddedFirstHartogs = ⟨ Forcing.HartogsSyntax.Hartogs model
  (ground-embed first-hartogs) (ground-embed Theory.Naturals.ω) ⟩
EmbeddedSecondHartogs = ⟨ Forcing.HartogsSyntax.Hartogs model
  (ground-embed second-hartogs) (ground-embed first-hartogs) ⟩
ModelNotContinuum = ⟨ Transfer.TargetSentence (Forcing.Continuum.notContinuumSentence Conclusion.Extension.structure) ⟩

generic-function : GenericFunction
generic-function = subst ⟨_⟩
  (Invariants.function (ground-embed Cohen.coordinates) (ground-embed Theory.Cohen.bits) generic-function-graph)
  Family.generic-function

cohen-real-family-injection : CohenRealFamilyInjection
cohen-real-family-injection =
  subst ⟨_⟩ (Invariants.function (ground-embed second-hartogs) cohen-family-power cohen-family-graph)
    (fst Family.injection) ,
  subst ⟨_⟩ (Invariants.injective cohen-family-graph) (snd Family.injection)

embedded-omega-natural : EmbeddedOmegaNatural
embedded-omega-natural = subst ⟨_⟩ (Invariants.natural (ground-embed Theory.Naturals.ω)) Family.embedded-omega-natural

embedded-omega-canonical : ground-embed Theory.Naturals.ω ≡ Generic.model-omega
embedded-omega-canonical = Generic.Naturals.natural-unique (ground-embed Theory.Naturals.ω) Generic.model-omega
  embedded-omega-natural Generic.model-omega-natural

cohen-real-family-power : CohenRealFamilyPower
cohen-real-family-power = subst ⟨_⟩ (Invariants.power cohen-family-power (ground-embed Theory.Naturals.ω)) Family.power-law

embedded-first-hartogs : EmbeddedFirstHartogs
embedded-first-hartogs = subst ⟨_⟩ (Invariants.hartogs (ground-embed first-hartogs) (ground-embed Theory.Naturals.ω))
  (FamilyTransport.along
    (ground-embed NonCH.first-hartogs) (ground-embed first-hartogs)
    (ground-embed Theory.Naturals.ω) (ground-embed Theory.Naturals.ω)
    (cong ground-embed (sym first-hartogs-reading)) refl Conclusion.embedded-first-hartogs)

embedded-second-hartogs : EmbeddedSecondHartogs
embedded-second-hartogs = subst ⟨_⟩ (Invariants.hartogs (ground-embed second-hartogs) (ground-embed first-hartogs))
  (FamilyTransport.along
    (ground-embed NonCH.second-hartogs) (ground-embed second-hartogs)
    (ground-embed NonCH.first-hartogs) (ground-embed first-hartogs)
    (cong ground-embed (sym canonical-second-reading))
    (cong ground-embed (sym first-hartogs-reading)) Conclusion.embedded-second-hartogs)

embedded-first-hartogs-canonical : ground-embed first-hartogs ≡ Generic.model-first-hartogs
embedded-first-hartogs-canonical = Generic.Hartogs.hartogs-unique
  (ground-embed first-hartogs) Generic.model-first-hartogs Generic.model-omega
  (ModelTransport.along (ground-embed first-hartogs) (ground-embed first-hartogs)
    (ground-embed Theory.Naturals.ω) Generic.model-omega refl embedded-omega-canonical embedded-first-hartogs)
  (Generic.model-hartogs-law Generic.model-omega)

embedded-second-hartogs-canonical : ground-embed second-hartogs ≡ Generic.model-second-hartogs
embedded-second-hartogs-canonical = Generic.Hartogs.hartogs-unique
  (ground-embed second-hartogs) Generic.model-second-hartogs Generic.model-first-hartogs
  (ModelTransport.along (ground-embed second-hartogs) (ground-embed second-hartogs)
    (ground-embed first-hartogs) Generic.model-first-hartogs refl
    embedded-first-hartogs-canonical embedded-second-hartogs)
  (Generic.model-hartogs-law Generic.model-first-hartogs)

model-not-continuum : ModelNotContinuum
model-not-continuum = subst ⟨_⟩ (Transfer.pure-sentence-agreement (Forcing.Continuum.notContinuumSentence Conclusion.Extension.structure))
  (Conclusion.not-continuum-sentence canonical-second-reading)
