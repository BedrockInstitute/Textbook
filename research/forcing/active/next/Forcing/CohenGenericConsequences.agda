{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CohenGenericConsequences {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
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
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _⇒̃_ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Source = Forcing.CohenNotCH.FromZFC 𝒮 model describes using ( first-hartogs; second-hartogs; module Naturals; module OnCardinal )

  module OnCardinal (κ : S) where

    module Cohen = Source.OnCardinal.Cohen κ

    module AtGeneric (U : S → Ω♯ (ℓ-suc ℓ))
      (generic : Generic Cohen.carrier Cohen.relation Cohen.carrier U) where

      private module Conclusion = Source.OnCardinal.AtGeneric κ U generic using ( NotContinuum; embedded-first-hartogs; embedded-second-hartogs; not-continuum; module Extension; module Family; module Ground )
      module Extension = Conclusion.Extension using ( describesQ; Carrier; structure )
      module Ground = Conclusion.Ground using ( embed )
      private module Naturals = Forcing.OrdinaryNaturals.FromZFC Extension.structure Conclusion.Family.Choice.ordinaryZFC Extension.describesQ using ( natural-unique; omega-natural; ω )
      private module Hartogs = Forcing.OrdinaryHartogs.FromZFC Extension.structure Conclusion.Family.Choice.ordinaryZFC Extension.describesQ using ( hartogs; hartogs-law; hartogs-unique )
      private module Target = FOL.Semantics.At Extension.structure (stableTruth (ZFStructure.S Extension.structure)) ⊥₀ (⊥₀-rec {A = ZFStructure.S Extension.structure}) using ( _⊨_ )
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
        (subst (λ a → ⟨ Forcing.HartogsSyntax.Hartogs Extension.structure (embed Source.first-hartogs) a ⟩♯)
          embedded-omega-canonical Conclusion.embedded-first-hartogs)
        (Hartogs.hartogs-law model-omega)

      EmbeddedSecondHartogsCanonical : Type _
      EmbeddedSecondHartogsCanonical = embed Source.second-hartogs ≡ model-second-hartogs

      embedded-second-hartogs-canonical : EmbeddedSecondHartogsCanonical
      embedded-second-hartogs-canonical = Hartogs.hartogs-unique
        (embed Source.second-hartogs) model-second-hartogs model-first-hartogs
        (subst (λ a → ⟨ Forcing.HartogsSyntax.Hartogs Extension.structure (embed Source.second-hartogs) a ⟩♯)
          embedded-first-hartogs-canonical Conclusion.embedded-second-hartogs)
        (Hartogs.hartogs-law model-first-hartogs)

      NotContinuumLaw : Type _
      NotContinuumLaw = κ ≡ Source.second-hartogs → Conclusion.NotContinuum

      not-continuum : NotContinuumLaw
      not-continuum = Conclusion.not-continuum

      NotOmegaContinuumLaw : Type _
      NotOmegaContinuumLaw = κ ≡ Source.second-hartogs
        → ⟨ Forcing.OmegaContinuum.OmegaContinuum Extension.structure ⇒̃ ⊥̃ ⟩♯

      not-omega-continuum : NotOmegaContinuumLaw
      not-omega-continuum same = Forcing.OmegaContinuum.FromZFC.not-continuum-implies-not-omega
        Extension.structure Conclusion.Family.Choice.ordinaryZFC Extension.describesQ (not-continuum same)

      NotGeneralizedContinuumLaw : Type _
      NotGeneralizedContinuumLaw = κ ≡ Source.second-hartogs
        → ⟨ Forcing.GeneralizedContinuum.GeneralizedContinuum Extension.structure ⇒̃ ⊥̃ ⟩♯

      not-generalized-continuum : NotGeneralizedContinuumLaw
      not-generalized-continuum same = Forcing.GeneralizedContinuum.FromZFC.not-continuum-implies-not-generalized
        Extension.structure Conclusion.Family.Choice.ordinaryZFC Extension.describesQ (not-continuum same)

      ModelsNotOmegaContinuum : Type _
      ModelsNotOmegaContinuum = κ ≡ Source.second-hartogs
        → ⟨ Target._⊨_ [] (Forcing.OmegaContinuum.notOmegaContinuumSentence Extension.structure) ⟩♯

      models-not-omega-continuum : ModelsNotOmegaContinuum
      models-not-omega-continuum same = subst
        {x = Forcing.OmegaContinuum.OmegaContinuum Extension.structure ⇒̃ ⊥̃}
        {y = Target._⊨_ [] (Forcing.OmegaContinuum.notOmegaContinuumSentence Extension.structure)} ⟨_⟩♯
        (sym (Forcing.OmegaContinuum.WithConstants.not-omega-continuum-reading Extension.structure ⊥₀ (⊥₀-rec {A = ZFStructure.S Extension.structure})))
        (not-omega-continuum same)

      ModelsNotGeneralizedContinuum : Type _
      ModelsNotGeneralizedContinuum = κ ≡ Source.second-hartogs
        → ⟨ Target._⊨_ [] (Forcing.GeneralizedContinuum.notGeneralizedContinuumSentence Extension.structure) ⟩♯

      models-not-generalized-continuum : ModelsNotGeneralizedContinuum
      models-not-generalized-continuum same = subst
        {x = Forcing.GeneralizedContinuum.GeneralizedContinuum Extension.structure ⇒̃ ⊥̃}
        {y = Target._⊨_ [] (Forcing.GeneralizedContinuum.notGeneralizedContinuumSentence Extension.structure)} ⟨_⟩♯
        (sym (Forcing.GeneralizedContinuum.WithConstants.not-generalized-continuum-reading Extension.structure ⊥₀ (⊥₀-rec {A = ZFStructure.S Extension.structure})))
        (not-generalized-continuum same)
