{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.CohenCompatibility {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( ¬̇_ )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Generic 𝒮 using ( Generic )
import FOL.Semantics
import Forcing.CohenNotCH
import Forcing.CohenGenericConsequences
import Compatibility.OrdinaryTheory
import Compatibility.ContinuumSyntax
import Forcing.OrdinaryProfileAlignment
import Forcing.ContinuumPredicateAlignment

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module Source = Forcing.CohenNotCH.FromZFC 𝒮 model lem
  private module Consequences = Forcing.CohenGenericConsequences.FromZFC 𝒮 model lem

  module OnCardinal (κ : S) where

    module Cohen = Consequences.OnCardinal.Cohen κ

    module AtGeneric (U : S → hProp ℓ)
      (generic : Generic Cohen.carrier Cohen.relation Cohen.carrier U) where

      private module Conclusion = Consequences.OnCardinal.AtGeneric κ U generic
      open Conclusion public
        using ( module Extension; module Ground; model-omega; model-first-hartogs; model-second-hartogs
              ; embedded-omega-canonical; embedded-first-hartogs-canonical; embedded-second-hartogs-canonical
              ; not-continuum; not-omega-continuum; not-generalized-continuum
              ; models-not-omega-continuum; models-not-generalized-continuum )
      private module Theory = Compatibility.OrdinaryTheory Extension.structure
      private module Sentences = Compatibility.ContinuumSyntax Extension.structure
      private module Literal = FOL.Semantics.At Extension.structure Extension.Carrier id
      private module Agreement = Forcing.ContinuumPredicateAlignment.FromZFC Extension.structure Extension.ordinaryZFC lem

      historical-ordinary-zfc : Theory.OrdinaryZFC
      historical-ordinary-zfc = Forcing.OrdinaryProfileAlignment.FromZFC.ordinaryZFC Extension.structure Extension.ordinaryZFC lem

      models-historical-not-ch : κ ≡ Source.second-hartogs → ⟨ Literal._⊨_ [] Sentences.¬CHsent ⟩
      models-historical-not-ch same = subst ⟨_⟩ (sym Agreement.not-ch-sentence-reading) (not-continuum same)

      models-historical-not-gch-omega : κ ≡ Source.second-hartogs
        → ⟨ Literal._⊨_ [] (¬̇ Sentences.GCHωsent) ⟩
      models-historical-not-gch-omega same = subst ⟨_⟩ (sym Agreement.not-omega-sentence-reading)
        (not-omega-continuum same)
