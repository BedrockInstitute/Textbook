{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.CohenQuotient {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Forcing.Generic 𝒮 using ( Generic )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import FOL.Semantics
import Forcing.CohenNotCH
import Forcing.QuotientPresentation
import Forcing.OrdinaryTheory
import Forcing.Continuum
import Forcing.RegularOpenQuotient
import Forcing.OrdinaryModelTransport

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module CohenTheorem = Forcing.CohenNotCH.FromZFC 𝒮 model lem

  module OnCardinal (κ : S) where

    module Cohen = CohenTheorem.OnCardinal.Cohen κ using ( carrier; relation; order )

    module AtGeneric (U : S → hProp ℓ) (generic : Generic Cohen.carrier Cohen.relation Cohen.carrier U) where

      module Source = CohenTheorem.OnCardinal.AtGeneric κ U generic using ( module Extension; module Ground; not-continuum-sentence )
      module Bridge = Forcing.RegularOpenQuotient.FromZFC.AtOrder.AtGeneric
        𝒮 model lem Cohen.carrier Cohen.relation Cohen.carrier Cohen.order U generic
      module Poset = Source.Extension
      module Boolean = Bridge.Comparison.Boolean
      private module Representatives = Forcing.QuotientPresentation Poset.structure Poset.ValidName Poset.value Poset.representative
      private module Presentation = Representatives.Along Bridge.Comparison.Poset.membership (λ s t → Poset.value-membership s t ∙ sym (Bridge.Comparison.Poset.value-membership s t))

      open Bridge public using ( forward; backward; source-roundtrip; target-roundtrip; equivalence; equality-agreement )

      membership-agreement : (x y : Poset.Carrier)
        → Poset.membership x y ≡ Boolean.membership (forward x) (forward y)
      membership-agreement x y = Presentation.agreement x y ∙ Bridge.membership-agreement x y

      module Transport = Forcing.OrdinaryModelTransport Poset.structure Boolean.structure
        forward backward source-roundtrip target-roundtrip equality-agreement membership-agreement
      module Semantics = Transport.Semantics
      open Transport public using ( pure-agreement )

      ordinaryZFC : Forcing.OrdinaryTheory.OrdinaryZFC Boolean.structure
      ordinaryZFC = Transport.FromZFC.ordinaryZFC Poset.ordinaryZFC

      not-continuum-sentence : κ ≡ CohenTheorem.second-hartogs
        → ⟨ FOL.Semantics.At._⊨_ Boolean.structure ⊥₀ ⊥₀-rec []
          (Forcing.Continuum.notContinuumSentence Boolean.structure) ⟩
      not-continuum-sentence same = subst ⟨_⟩
        (pure-agreement (Forcing.Continuum.notContinuumSentence Poset.structure) [])
        (Source.not-continuum-sentence same)
