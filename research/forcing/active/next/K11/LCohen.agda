{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )

module K11.LCohen {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import FOL.ZFStructure using ( ZFStructure )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
import Forcing.HartogsSyntax
import Forcing.HartogsTransport
import Forcing.OrdinarySemanticInvariants
import Forcing.OrdinaryModelTransport
import Forcing.Continuum
import Forcing.CohenNotCH
import K11.LGroundTheory
import K11.LGeneric

module Theory = K11.LGroundTheory {ℓ} ds Ω♯r using ( ordinaryZFC; module CohenFamily; module Ground; module Hartogs; module Naturals )
module Ground = Theory.Ground using ( Carrier; structure; describes )
open ZFStructure Ground.structure using ( S )

abstract
  first-hartogs : S
  first-hartogs = Theory.Hartogs.hartogs Theory.Naturals.ω

  first-hartogs-reading : first-hartogs ≡ Theory.Hartogs.hartogs Theory.Naturals.ω
  first-hartogs-reading = refl

  second-hartogs : S
  second-hartogs = Theory.Hartogs.hartogs first-hartogs

  second-hartogs-reading : second-hartogs ≡ Theory.Hartogs.hartogs first-hartogs
  second-hartogs-reading = refl

private module NonCH = Forcing.CohenNotCH.FromZFC Ground.structure Theory.ordinaryZFC Ground.describes using ( first-hartogs; second-hartogs; module OnCardinal )
private module NonCHκ = NonCH.OnCardinal second-hartogs using ( module Cohen; module AtGeneric )
private module Cohen = NonCHκ.Cohen using ( base; base-positive; carrier; order; relation )
module Generic = K11.LGeneric.OnPositiveOrder {ℓ} ds Ω♯r
  Cohen.carrier Cohen.relation Cohen.carrier Cohen.order Cohen.base Cohen.base-positive using ( filter; generic; model; model-first-hartogs; model-hartogs-law; model-omega; model-omega-natural; model-ordinary-zfc; model-second-hartogs; module Hartogs; module Naturals )
private module Conclusion = NonCHκ.AtGeneric Generic.filter Generic.generic using ( embedded-first-hartogs; embedded-second-hartogs; not-continuum-sentence; module Extension )
private module FamilyCardinal = Theory.CohenFamily.OnCardinal second-hartogs using ( module AtGeneric )
module Family = FamilyCardinal.AtGeneric Generic.filter Generic.generic using ( EmbeddedOmegaNatural; FamilyInjection; FamilyPowerLaw; GenericFunctionLaw; embedded-omega-natural; generic-function; injection; power-law; module Extension; module Family; module Function; module Ground )

private
  canonical-second-reading : second-hartogs ≡ NonCH.second-hartogs
  canonical-second-reading = second-hartogs-reading ∙ cong Theory.Hartogs.hartogs first-hartogs-reading

open Generic public using ( model; model-ordinary-zfc )

family-structure-model : Family.Extension.structure ≡ model
family-structure-model = refl

private
  module Invariants = Forcing.OrdinarySemanticInvariants Family.Extension.structure model (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl) (λ _ _ → refl) (λ _ _ → refl) using ( natural; hartogs )
  module Transfer = Forcing.OrdinaryModelTransport Conclusion.Extension.structure model (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl) (λ _ _ → refl) (λ _ _ → refl) using ( pure-sentence-agreement; TargetSentence )
  module FamilyTransport = Forcing.HartogsTransport Family.Extension.structure using ( along )
  module ModelTransport = Forcing.HartogsTransport model using ( along )

open Family.Ground public using () renaming ( embed to ground-embed )
open Family.Function public using () renaming ( graph to generic-function-graph )
open Family.Family public using () renaming ( power to cohen-family-power; graph to cohen-family-graph )

GenericFunction CohenRealFamilyInjection EmbeddedOmegaNatural CohenRealFamilyPower : Type (ℓ-suc ℓ)
GenericFunction = Family.GenericFunctionLaw
CohenRealFamilyInjection = Family.FamilyInjection
EmbeddedOmegaNatural = Family.EmbeddedOmegaNatural
CohenRealFamilyPower = Family.FamilyPowerLaw

generic-function : GenericFunction
generic-function = Family.generic-function

cohen-real-family-injection : CohenRealFamilyInjection
cohen-real-family-injection = Family.injection

embedded-omega-natural : EmbeddedOmegaNatural
embedded-omega-natural = Family.embedded-omega-natural

cohen-real-family-power : CohenRealFamilyPower
cohen-real-family-power = Family.power-law

EmbeddedFirstHartogs EmbeddedSecondHartogs ModelNotContinuum : Type (ℓ-suc ℓ)
EmbeddedFirstHartogs = ⟨ Forcing.HartogsSyntax.Hartogs model
  (ground-embed first-hartogs) (ground-embed Theory.Naturals.ω) ⟩♯
EmbeddedSecondHartogs = ⟨ Forcing.HartogsSyntax.Hartogs model
  (ground-embed second-hartogs) (ground-embed first-hartogs) ⟩♯
ModelNotContinuum = ⟨ Transfer.TargetSentence (Forcing.Continuum.notContinuumSentence Conclusion.Extension.structure) ⟩♯

embedded-omega-canonical : ground-embed Theory.Naturals.ω ≡ Generic.model-omega
embedded-omega-canonical = Generic.Naturals.natural-unique (ground-embed Theory.Naturals.ω) Generic.model-omega
  (subst ⟨_⟩♯ (Invariants.natural (ground-embed Theory.Naturals.ω)) Family.embedded-omega-natural) Generic.model-omega-natural

embedded-first-hartogs : EmbeddedFirstHartogs
embedded-first-hartogs = subst ⟨_⟩♯ (Invariants.hartogs (ground-embed first-hartogs) (ground-embed Theory.Naturals.ω))
  (FamilyTransport.along
    (ground-embed NonCH.first-hartogs) (ground-embed first-hartogs)
    (ground-embed Theory.Naturals.ω) (ground-embed Theory.Naturals.ω)
    (cong ground-embed (sym first-hartogs-reading)) refl Conclusion.embedded-first-hartogs)

embedded-second-hartogs : EmbeddedSecondHartogs
embedded-second-hartogs = subst ⟨_⟩♯ (Invariants.hartogs (ground-embed second-hartogs) (ground-embed first-hartogs))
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
model-not-continuum = subst ⟨_⟩♯ (Transfer.pure-sentence-agreement (Forcing.Continuum.notContinuumSentence Conclusion.Extension.structure))
  (Conclusion.not-continuum-sentence canonical-second-reading)
