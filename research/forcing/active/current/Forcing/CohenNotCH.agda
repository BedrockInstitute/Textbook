{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.CohenNotCH {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Generic 𝒮 using ( Generic )
import FOL.Semantics
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryHartogs
import Forcing.CohenFamily
import Forcing.CohenCCC
import Forcing.CCCCardinals
import Forcing.QuotientPresentation
import Forcing.HartogsSyntax
import Forcing.FunctionSyntax
import Forcing.Continuum

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model
  module Hartogs = Forcing.OrdinaryHartogs.FromZFC 𝒮 model lem
  private module Families = Forcing.CohenFamily.FromZFC 𝒮 model lem
  private module Chain = Forcing.CohenCCC.FromZFC 𝒮 model lem
  private module Cardinals = Forcing.CCCCardinals.FromZFC 𝒮 model lem

  first-hartogs : S
  first-hartogs = Hartogs.hartogs Naturals.ω

  second-hartogs : S
  second-hartogs = Hartogs.hartogs first-hartogs

  module OnCardinal (κ : S) where

    private module FamilyCardinal = Families.OnCardinal κ
    module Cohen = FamilyCardinal.Cohen

    module AtGeneric (U : S → hProp ℓ)
      (generic : Generic Cohen.carrier Cohen.relation Cohen.carrier U) where

      module Family = FamilyCardinal.AtGeneric U generic
      module Extension = Family.Extension
      module Ground = Family.Ground
      private module Preservation = Cardinals.AtGeneric Cohen.carrier Cohen.relation Cohen.carrier Cohen.order U generic
      private module Bounds = Preservation.AtBase Cohen.base Family.base-generic
      private module Presentation = Forcing.QuotientPresentation Extension.structure Extension.ValidName Extension.value Extension.representative
      private module Agreement = Presentation.Along Preservation.Extension.membership (λ s t → Extension.value-membership s t ∙ sym (Preservation.Extension.value-membership s t))
      private module TargetHartogs = Forcing.OrdinaryHartogs.FromZFC Extension.structure Extension.ordinaryZFC lem
      private module TargetContinuum = Forcing.Continuum.FromZFC Extension.structure Extension.ordinaryZFC lem
      private module Functions = Forcing.FunctionSyntax Extension.structure
      private module Semantics = FOL.Semantics.At Extension.structure ⊥₀ ⊥₀-rec
      open Ground using ( embed )

      embedded-first-hartogs : ⟨ Forcing.HartogsSyntax.Hartogs Extension.structure
        (embed first-hartogs) (embed Naturals.ω) ⟩
      embedded-first-hartogs = Agreement.to-left
        (λ member → Forcing.HartogsSyntax.Hartogs (Presentation.with-membership member)
          (embed first-hartogs) (embed Naturals.ω))
        (Bounds.preserves-first-hartogs Naturals.ω Naturals.omega-natural
          (Chain.OnCardinal.countable-chain-condition κ))

      embedded-second-hartogs : ⟨ Forcing.HartogsSyntax.Hartogs Extension.structure
        (embed second-hartogs) (embed first-hartogs) ⟩
      embedded-second-hartogs = Agreement.to-left
        (λ member → Forcing.HartogsSyntax.Hartogs (Presentation.with-membership member)
          (embed second-hartogs) (embed first-hartogs))
        (Bounds.preserves-second-hartogs Naturals.ω Naturals.omega-natural
          (Chain.OnCardinal.countable-chain-condition κ))

      second-not-first : ⟨ Functions.CardinalLE (embed second-hartogs) (embed first-hartogs) ⇒ ⊥ {ℓ} ⟩
      second-not-first = TargetHartogs.not-injection (embed second-hartogs) (embed first-hartogs)
        embedded-second-hartogs

      not-continuum-sentence : κ ≡ second-hartogs
        → ⟨ Semantics._⊨_ [] (Forcing.Continuum.notContinuumSentence Extension.structure) ⟩
      not-continuum-sentence same = TargetContinuum.not-continuum-sentence
        (embed Naturals.ω) Family.Family.power (embed first-hartogs) (embed second-hartogs)
        Family.embedded-omega-natural Family.power-law embedded-first-hartogs
        (subst (λ A → ⟨ Functions.CardinalLE (embed A) Family.Family.power ⟩) same
          ∣ Family.Family.graph , Family.injection ∣₁)
        second-not-first

  module OnSecondHartogs where

    module Cohen = OnCardinal.Cohen second-hartogs

    module AtGeneric (U : S → hProp ℓ)
      (generic : Generic Cohen.carrier Cohen.relation Cohen.carrier U) where

      open OnCardinal.AtGeneric second-hartogs U generic public
        using ( module Family; module Extension; module Ground; embedded-first-hartogs; embedded-second-hartogs; second-not-first )

      not-continuum-sentence : ⟨ FOL.Semantics.At._⊨_ Extension.structure ⊥₀ ⊥₀-rec []
        (Forcing.Continuum.notContinuumSentence Extension.structure) ⟩
      not-continuum-sentence = OnCardinal.AtGeneric.not-continuum-sentence second-hartogs U generic refl
