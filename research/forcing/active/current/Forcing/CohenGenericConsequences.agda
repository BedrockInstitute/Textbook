{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.CohenGenericConsequences {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Generic 𝒮 using ( Generic )
import FOL.Semantics
import Forcing.CohenNotCH
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryHartogs
import Forcing.HartogsSyntax
import Forcing.Continuum
import Forcing.OmegaContinuum
import Forcing.GeneralizedContinuum

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module Source = Forcing.CohenNotCH.FromZFC 𝒮 model lem using ( first-hartogs; second-hartogs; module Naturals; module OnCardinal )

  module OnCardinal (κ : S) where

    module Cohen = Source.OnCardinal.Cohen κ

    module AtGeneric (U : S → hProp ℓ)
      (generic : Generic Cohen.carrier Cohen.relation Cohen.carrier U) where

      private module Conclusion = Source.OnCardinal.AtGeneric κ U generic using ( embedded-first-hartogs; embedded-second-hartogs; not-continuum-sentence; module Extension; module Family; module Ground )
      module Extension = Conclusion.Extension using ( Carrier; ordinaryZFC; structure )
      module Ground = Conclusion.Ground using ( embed )
      private module Naturals = Forcing.OrdinaryNaturals.FromZFC Extension.structure Extension.ordinaryZFC using ( natural-unique; omega-natural; ω )
      private module Hartogs = Forcing.OrdinaryHartogs.FromZFC Extension.structure Extension.ordinaryZFC lem using ( hartogs; hartogs-law; hartogs-unique )
      private module Target = FOL.Semantics.At Extension.structure ⊥₀ ⊥₀-rec using ( _⊨_ )
      open Ground using ( embed )

      model-omega : Extension.Carrier
      model-omega = Naturals.ω

      model-first-hartogs : Extension.Carrier
      model-first-hartogs = Hartogs.hartogs model-omega

      model-second-hartogs : Extension.Carrier
      model-second-hartogs = Hartogs.hartogs model-first-hartogs

      embedded-omega-canonical : embed Source.Naturals.ω ≡ model-omega
      embedded-omega-canonical = Naturals.natural-unique
        (embed Source.Naturals.ω) model-omega
        Conclusion.Family.embedded-omega-natural Naturals.omega-natural

      EmbeddedFirstHartogsCanonical : Type _
      EmbeddedFirstHartogsCanonical = embed Source.first-hartogs ≡ model-first-hartogs

      embedded-first-hartogs-canonical : EmbeddedFirstHartogsCanonical
      embedded-first-hartogs-canonical = Hartogs.hartogs-unique
        (embed Source.first-hartogs) model-first-hartogs model-omega
        (subst (λ a → ⟨ Forcing.HartogsSyntax.Hartogs Extension.structure (embed Source.first-hartogs) a ⟩)
          embedded-omega-canonical Conclusion.embedded-first-hartogs)
        (Hartogs.hartogs-law model-omega)

      EmbeddedSecondHartogsCanonical : Type _
      EmbeddedSecondHartogsCanonical = embed Source.second-hartogs ≡ model-second-hartogs

      embedded-second-hartogs-canonical : EmbeddedSecondHartogsCanonical
      embedded-second-hartogs-canonical = Hartogs.hartogs-unique
        (embed Source.second-hartogs) model-second-hartogs model-first-hartogs
        (subst (λ a → ⟨ Forcing.HartogsSyntax.Hartogs Extension.structure (embed Source.second-hartogs) a ⟩)
          embedded-first-hartogs-canonical Conclusion.embedded-second-hartogs)
        (Hartogs.hartogs-law model-first-hartogs)

      NotContinuumLaw : Type _
      NotContinuumLaw = κ ≡ Source.second-hartogs
        → ⟨ Forcing.Continuum.Continuum Extension.structure ⇒ ⊥ {ℓ} ⟩

      not-continuum : NotContinuumLaw
      not-continuum same = subst ⟨_⟩
        (Forcing.Continuum.WithConstants.not-continuum-reading Extension.structure ⊥₀ ⊥₀-rec)
        (Conclusion.not-continuum-sentence same)

      NotOmegaContinuumLaw : Type _
      NotOmegaContinuumLaw = κ ≡ Source.second-hartogs
        → ⟨ Forcing.OmegaContinuum.OmegaContinuum Extension.structure ⇒ ⊥ {ℓ} ⟩

      not-omega-continuum : NotOmegaContinuumLaw
      not-omega-continuum same = Forcing.OmegaContinuum.FromZFC.not-continuum-implies-not-omega
        Extension.structure Extension.ordinaryZFC lem (not-continuum same)

      NotGeneralizedContinuumLaw : Type _
      NotGeneralizedContinuumLaw = κ ≡ Source.second-hartogs
        → ⟨ Forcing.GeneralizedContinuum.GeneralizedContinuum Extension.structure ⇒ ⊥ {ℓ} ⟩

      not-generalized-continuum : NotGeneralizedContinuumLaw
      not-generalized-continuum same = Forcing.GeneralizedContinuum.FromZFC.not-continuum-implies-not-generalized
        Extension.structure Extension.ordinaryZFC lem (not-continuum same)

      ModelsNotOmegaContinuum : Type _
      ModelsNotOmegaContinuum = κ ≡ Source.second-hartogs
        → ⟨ Target._⊨_ [] (Forcing.OmegaContinuum.notOmegaContinuumSentence Extension.structure) ⟩

      models-not-omega-continuum : ModelsNotOmegaContinuum
      models-not-omega-continuum same = subst ⟨_⟩
        (sym (Forcing.OmegaContinuum.WithConstants.not-omega-continuum-reading Extension.structure ⊥₀ ⊥₀-rec))
        (not-omega-continuum same)

      ModelsNotGeneralizedContinuum : Type _
      ModelsNotGeneralizedContinuum = κ ≡ Source.second-hartogs
        → ⟨ Target._⊨_ [] (Forcing.GeneralizedContinuum.notGeneralizedContinuumSentence Extension.structure) ⟩

      models-not-generalized-continuum : ModelsNotGeneralizedContinuum
      models-not-generalized-continuum same = subst ⟨_⟩
        (sym (Forcing.GeneralizedContinuum.WithConstants.not-generalized-continuum-reading Extension.structure ⊥₀ ⊥₀-rec))
        (not-generalized-continuum same)
