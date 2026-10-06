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

  private module Source = Forcing.CohenNotCH.FromZFC 𝒮 model lem

  module OnCardinal (κ : S) where

    module Cohen = Source.OnCardinal.Cohen κ

    module AtGeneric (U : S → hProp ℓ)
      (generic : Generic Cohen.carrier Cohen.relation Cohen.carrier U) where

      private module Conclusion = Source.OnCardinal.AtGeneric κ U generic
      module Extension = Conclusion.Extension
      module Ground = Conclusion.Ground
      private module Naturals = Forcing.OrdinaryNaturals.FromZFC Extension.structure Extension.ordinaryZFC
      private module Hartogs = Forcing.OrdinaryHartogs.FromZFC Extension.structure Extension.ordinaryZFC lem
      private module Target = FOL.Semantics.At Extension.structure ⊥₀ ⊥₀-rec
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

      embedded-first-hartogs-canonical : embed Source.first-hartogs ≡ model-first-hartogs
      embedded-first-hartogs-canonical = Hartogs.hartogs-unique
        (embed Source.first-hartogs) model-first-hartogs model-omega
        (subst (λ a → ⟨ Forcing.HartogsSyntax.Hartogs Extension.structure (embed Source.first-hartogs) a ⟩)
          embedded-omega-canonical Conclusion.embedded-first-hartogs)
        (Hartogs.hartogs-law model-omega)

      embedded-second-hartogs-canonical : embed Source.second-hartogs ≡ model-second-hartogs
      embedded-second-hartogs-canonical = Hartogs.hartogs-unique
        (embed Source.second-hartogs) model-second-hartogs model-first-hartogs
        (subst (λ a → ⟨ Forcing.HartogsSyntax.Hartogs Extension.structure (embed Source.second-hartogs) a ⟩)
          embedded-first-hartogs-canonical Conclusion.embedded-second-hartogs)
        (Hartogs.hartogs-law model-first-hartogs)

      not-continuum : κ ≡ Source.second-hartogs
        → ⟨ Forcing.Continuum.Continuum Extension.structure ⇒ ⊥ {ℓ} ⟩
      not-continuum same = subst ⟨_⟩
        (Forcing.Continuum.WithConstants.not-continuum-reading Extension.structure ⊥₀ ⊥₀-rec)
        (Conclusion.not-continuum-sentence same)

      not-omega-continuum : κ ≡ Source.second-hartogs
        → ⟨ Forcing.OmegaContinuum.OmegaContinuum Extension.structure ⇒ ⊥ {ℓ} ⟩
      not-omega-continuum same = Forcing.OmegaContinuum.FromZFC.not-continuum-implies-not-omega
        Extension.structure Extension.ordinaryZFC lem (not-continuum same)

      not-generalized-continuum : κ ≡ Source.second-hartogs
        → ⟨ Forcing.GeneralizedContinuum.GeneralizedContinuum Extension.structure ⇒ ⊥ {ℓ} ⟩
      not-generalized-continuum same = Forcing.GeneralizedContinuum.FromZFC.not-continuum-implies-not-generalized
        Extension.structure Extension.ordinaryZFC lem (not-continuum same)

      models-not-omega-continuum : κ ≡ Source.second-hartogs
        → ⟨ Target._⊨_ [] (Forcing.OmegaContinuum.notOmegaContinuumSentence Extension.structure) ⟩
      models-not-omega-continuum same = subst ⟨_⟩
        (sym (Forcing.OmegaContinuum.WithConstants.not-omega-continuum-reading Extension.structure ⊥₀ ⊥₀-rec))
        (not-omega-continuum same)

      models-not-generalized-continuum : κ ≡ Source.second-hartogs
        → ⟨ Target._⊨_ [] (Forcing.GeneralizedContinuum.notGeneralizedContinuumSentence Extension.structure) ⟩
      models-not-generalized-continuum same = subst ⟨_⟩
        (sym (Forcing.GeneralizedContinuum.WithConstants.not-generalized-continuum-reading Extension.structure ⊥₀ ⊥₀-rec))
        (not-generalized-continuum same)
