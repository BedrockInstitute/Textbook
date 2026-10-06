{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.CohenBooleanPresentation {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Forcing.Generic 𝒮 using ( Generic )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import FOL.Semantics
import Forcing.Cohen
import Forcing.CohenNotCH
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryHartogs
import Forcing.HartogsSyntax
import Forcing.OrdinaryTheory
import Forcing.FunctionSyntax
import Forcing.Continuum
import Forcing.OmegaContinuum
import Forcing.GeneralizedContinuum
import Compatibility.OrdinaryTheory
import Compatibility.ContinuumSyntax
import Forcing.OrdinaryProfileAlignment
import Forcing.ContinuumPredicateAlignment
import Forcing.CohenQuotient
import Forcing.OrdinarySemanticInvariants

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  module OnCardinal (κ : S) where

    module Cohen = Forcing.Cohen.FromZFC.OnCardinal 𝒮 model lem κ using ( carrier; relation; order )

    module AtGeneric (U : S → hProp ℓ) (generic : Generic Cohen.carrier Cohen.relation Cohen.carrier U) where

      module Bridge = Forcing.CohenQuotient.FromZFC.OnCardinal.AtGeneric 𝒮 model lem κ U generic
      open Bridge public using ( module Poset; module Boolean )
      open Bridge using ( forward; backward )

      opaque
        ordinaryZFC : Forcing.OrdinaryTheory.OrdinaryZFC Boolean.structure
        ordinaryZFC = Bridge.ordinaryZFC

      private module Conclusion = Forcing.CohenNotCH.FromZFC.OnCardinal.AtGeneric 𝒮 model lem κ U generic using ( module Family; module Ground; embedded-first-hartogs; embedded-second-hartogs )
      module Invariants = Forcing.OrdinarySemanticInvariants Poset.structure Boolean.structure
        forward backward Bridge.source-roundtrip Bridge.target-roundtrip Bridge.equality-agreement Bridge.membership-agreement using ( natural; hartogs; function; injective )
      private module Naturals = Forcing.OrdinaryNaturals.FromZFC Boolean.structure ordinaryZFC using ( natural-unique; omega-natural; ω )
      private module Hartogs = Forcing.OrdinaryHartogs.FromZFC Boolean.structure ordinaryZFC lem using ( hartogs; hartogs-law; hartogs-unique )

      embed : S → Boolean.Carrier
      embed x = forward (Conclusion.Ground.embed x)

      model-omega : Boolean.Carrier
      model-omega = Naturals.ω

      model-first-hartogs : Boolean.Carrier
      model-first-hartogs = Hartogs.hartogs model-omega

      model-second-hartogs : Boolean.Carrier
      model-second-hartogs = Hartogs.hartogs model-first-hartogs

      embedded-omega-canonical : embed (Forcing.CohenNotCH.FromZFC.Naturals.ω 𝒮 model lem) ≡ model-omega
      embedded-omega-canonical = Naturals.natural-unique
        (embed (Forcing.CohenNotCH.FromZFC.Naturals.ω 𝒮 model lem)) model-omega
        (subst ⟨_⟩ (Invariants.natural (Conclusion.Ground.embed (Forcing.CohenNotCH.FromZFC.Naturals.ω 𝒮 model lem)))
          Conclusion.Family.embedded-omega-natural) Naturals.omega-natural

      embedded-first-hartogs-canonical : embed (Forcing.CohenNotCH.FromZFC.first-hartogs 𝒮 model lem) ≡ model-first-hartogs
      embedded-first-hartogs-canonical = Hartogs.hartogs-unique
        (embed (Forcing.CohenNotCH.FromZFC.first-hartogs 𝒮 model lem)) model-first-hartogs model-omega
        (subst (λ X → ⟨ Forcing.HartogsSyntax.Hartogs Boolean.structure
          (embed (Forcing.CohenNotCH.FromZFC.first-hartogs 𝒮 model lem)) X ⟩) embedded-omega-canonical
          (subst ⟨_⟩ (Invariants.hartogs
            (Conclusion.Ground.embed (Forcing.CohenNotCH.FromZFC.first-hartogs 𝒮 model lem))
            (Conclusion.Ground.embed (Forcing.CohenNotCH.FromZFC.Naturals.ω 𝒮 model lem)))
            Conclusion.embedded-first-hartogs)) (Hartogs.hartogs-law model-omega)

      embedded-second-hartogs-canonical : embed (Forcing.CohenNotCH.FromZFC.second-hartogs 𝒮 model lem) ≡ model-second-hartogs
      embedded-second-hartogs-canonical = Hartogs.hartogs-unique
        (embed (Forcing.CohenNotCH.FromZFC.second-hartogs 𝒮 model lem)) model-second-hartogs model-first-hartogs
        (subst (λ X → ⟨ Forcing.HartogsSyntax.Hartogs Boolean.structure
          (embed (Forcing.CohenNotCH.FromZFC.second-hartogs 𝒮 model lem)) X ⟩) embedded-first-hartogs-canonical
          (subst ⟨_⟩ (Invariants.hartogs
            (Conclusion.Ground.embed (Forcing.CohenNotCH.FromZFC.second-hartogs 𝒮 model lem))
            (Conclusion.Ground.embed (Forcing.CohenNotCH.FromZFC.first-hartogs 𝒮 model lem)))
            Conclusion.embedded-second-hartogs)) (Hartogs.hartogs-law model-first-hartogs)

      family-power family-graph : Boolean.Carrier
      family-power = forward Conclusion.Family.Family.power
      family-graph = forward Conclusion.Family.Family.graph

      FamilyInjection : Type ℓ
      FamilyInjection = ⟨ Forcing.FunctionSyntax.Injection Boolean.structure (embed κ) family-power family-graph ⟩

      family-injection : FamilyInjection
      family-injection =
        subst ⟨_⟩ (Invariants.function (Conclusion.Ground.embed κ) Conclusion.Family.Family.power Conclusion.Family.Family.graph)
          (fst Conclusion.Family.injection) ,
        subst ⟨_⟩ (Invariants.injective Conclusion.Family.Family.graph) (snd Conclusion.Family.injection)

      NotContinuum NotOmegaContinuum NotGeneralizedContinuum : Type ℓ
      NotContinuum = ⟨ Forcing.Continuum.Continuum Boolean.structure ⇒ ⊥ {ℓ} ⟩
      NotOmegaContinuum = ⟨ Forcing.OmegaContinuum.OmegaContinuum Boolean.structure ⇒ ⊥ {ℓ} ⟩
      NotGeneralizedContinuum = ⟨ Forcing.GeneralizedContinuum.GeneralizedContinuum Boolean.structure ⇒ ⊥ {ℓ} ⟩

      not-continuum : κ ≡ Forcing.CohenNotCH.FromZFC.second-hartogs 𝒮 model lem → NotContinuum
      not-continuum same = subst ⟨_⟩
        (Forcing.Continuum.WithConstants.not-continuum-reading Boolean.structure ⊥₀ ⊥₀-rec)
        (Bridge.not-continuum-sentence same)

      not-omega-continuum : κ ≡ Forcing.CohenNotCH.FromZFC.second-hartogs 𝒮 model lem → NotOmegaContinuum
      not-omega-continuum same = Forcing.OmegaContinuum.FromZFC.not-continuum-implies-not-omega
        Boolean.structure ordinaryZFC lem (not-continuum same)

      not-generalized-continuum : κ ≡ Forcing.CohenNotCH.FromZFC.second-hartogs 𝒮 model lem → NotGeneralizedContinuum
      not-generalized-continuum same = Forcing.GeneralizedContinuum.FromZFC.not-continuum-implies-not-generalized
        Boolean.structure ordinaryZFC lem (not-continuum same)

      historical-ordinary-zfc : Compatibility.OrdinaryTheory.OrdinaryZFC Boolean.structure
      historical-ordinary-zfc = Forcing.OrdinaryProfileAlignment.FromZFC.ordinaryZFC Boolean.structure ordinaryZFC lem

      ModelsHistoricalNotCH : Type ℓ
      ModelsHistoricalNotCH = ⟨ FOL.Semantics.At._⊨_ Boolean.structure (ZFStructure.S Boolean.structure) id []
        (Compatibility.ContinuumSyntax.¬CHsent Boolean.structure) ⟩

      models-historical-not-ch : κ ≡ Forcing.CohenNotCH.FromZFC.second-hartogs 𝒮 model lem
        → ModelsHistoricalNotCH
      models-historical-not-ch same = subst ⟨_⟩
        (sym (Forcing.ContinuumPredicateAlignment.FromZFC.not-ch-sentence-reading Boolean.structure ordinaryZFC lem))
        (not-continuum same)
