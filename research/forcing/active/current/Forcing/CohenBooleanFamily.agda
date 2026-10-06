{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.CohenBooleanFamily {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( ¬̇_ )
open import Forcing.Generic 𝒮 using ( Generic )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import FOL.Semantics
import Forcing.Cohen
import Forcing.CohenNotCH
import Forcing.PowerSyntax
import Forcing.OmegaContinuum
import Forcing.GeneralizedContinuum
import Forcing.ContinuumPredicateAlignment
import Compatibility.ContinuumSyntax
import Forcing.CohenBooleanPresentation
import Forcing.OrdinarySemanticInvariants

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  module OnCardinal (κ : S) where

    module Cohen = Forcing.Cohen.FromZFC.OnCardinal 𝒮 model lem κ using ( carrier; relation )

    module AtGeneric (U : S → hProp ℓ) (generic : Generic Cohen.carrier Cohen.relation Cohen.carrier U) where

      module Presentation = Forcing.CohenBooleanPresentation.FromZFC.OnCardinal.AtGeneric 𝒮 model lem κ U generic using ( embed; embedded-omega-canonical; family-graph; family-power; model-omega; not-generalized-continuum; not-omega-continuum; ordinaryZFC; module Boolean; module Bridge )
      module Bridge = Presentation.Bridge using ( backward; equality-agreement; forward; membership-agreement; source-roundtrip; target-roundtrip; module Poset )
      module Boolean = Presentation.Boolean using ( membership; structure )
      private module Source = Forcing.CohenNotCH.FromZFC.OnCardinal.AtGeneric 𝒮 model lem κ U generic using ( module Family; module Ground )
      open Presentation using ( embed; model-omega; family-power; family-graph; ordinaryZFC )

      embed-injective : (a b : S) → embed a ≡ embed b → a ≡ b
      embed-injective a b equal = Source.Ground.injective a b
        (sym (Bridge.source-roundtrip (Source.Ground.embed a))
          ∙ cong Bridge.backward equal ∙ Bridge.source-roundtrip (Source.Ground.embed b))

      embed-membership : (a b : S) → Boolean.membership (embed a) (embed b) ≡ (a ∈ˢ b)
      embed-membership a b = sym (Bridge.membership-agreement (Source.Ground.embed a) (Source.Ground.embed b))
        ∙ Source.Family.ground-membership a b

      FamilyPowerLaw : Type ℓ
      FamilyPowerLaw = ⟨ Forcing.PowerSyntax.Power Boolean.structure family-power model-omega ⟩

      family-power-law : FamilyPowerLaw
      family-power-law = subst (λ ω → ⟨ Forcing.PowerSyntax.Power Boolean.structure family-power ω ⟩)
        Presentation.embedded-omega-canonical
        (subst ⟨_⟩ (Forcing.OrdinarySemanticInvariants.power Bridge.Poset.structure Boolean.structure
          Bridge.forward Bridge.backward Bridge.source-roundtrip Bridge.target-roundtrip
          Bridge.equality-agreement Bridge.membership-agreement Source.Family.Family.power
          (Source.Ground.embed (Forcing.CohenNotCH.FromZFC.Naturals.ω 𝒮 model lem))) Source.Family.power-law)

      ModelsNotOmegaContinuum ModelsNotGeneralizedContinuum ModelsHistoricalNotGCHω : Type ℓ
      ModelsNotOmegaContinuum = ⟨ FOL.Semantics.At._⊨_ Boolean.structure ⊥₀ ⊥₀-rec []
        (Forcing.OmegaContinuum.notOmegaContinuumSentence Boolean.structure) ⟩
      ModelsNotGeneralizedContinuum = ⟨ FOL.Semantics.At._⊨_ Boolean.structure ⊥₀ ⊥₀-rec []
        (Forcing.GeneralizedContinuum.notGeneralizedContinuumSentence Boolean.structure) ⟩
      ModelsHistoricalNotGCHω = ⟨ FOL.Semantics.At._⊨_ Boolean.structure (ZFStructure.S Boolean.structure) id []
        (¬̇ Compatibility.ContinuumSyntax.GCHωsent Boolean.structure) ⟩

      models-not-omega-continuum : κ ≡ Forcing.CohenNotCH.FromZFC.second-hartogs 𝒮 model lem
        → ModelsNotOmegaContinuum
      models-not-omega-continuum same = subst ⟨_⟩
        (sym (Forcing.OmegaContinuum.WithConstants.not-omega-continuum-reading Boolean.structure ⊥₀ ⊥₀-rec))
        (Presentation.not-omega-continuum same)

      models-not-generalized-continuum : κ ≡ Forcing.CohenNotCH.FromZFC.second-hartogs 𝒮 model lem
        → ModelsNotGeneralizedContinuum
      models-not-generalized-continuum same = subst ⟨_⟩
        (sym (Forcing.GeneralizedContinuum.WithConstants.not-generalized-continuum-reading Boolean.structure ⊥₀ ⊥₀-rec))
        (Presentation.not-generalized-continuum same)

      models-historical-not-gch-omega : κ ≡ Forcing.CohenNotCH.FromZFC.second-hartogs 𝒮 model lem
        → ModelsHistoricalNotGCHω
      models-historical-not-gch-omega same = subst ⟨_⟩
        (sym (Forcing.ContinuumPredicateAlignment.FromZFC.not-omega-sentence-reading Boolean.structure ordinaryZFC lem))
        (Presentation.not-omega-continuum same)
