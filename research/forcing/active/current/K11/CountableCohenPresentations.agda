{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module K11.CountableCohenPresentations {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.Cohen
import Forcing.CohenNotCH
import Forcing.OrdinaryTheory
import Forcing.Continuum
import FOL.Semantics
import K11.CountableRegularOpen
import Forcing.CohenQuotient

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ)
  (enumeration : ℕ → S)
  (covers : (x : S) → ∥ Σ[ n ∶ ℕ ] (enumeration n ≡ x) ∥₁) where

  second-hartogs : S
  second-hartogs = Forcing.CohenNotCH.FromZFC.second-hartogs 𝒮 model lem

  module Cohen = Forcing.Cohen.FromZFC.OnCardinal 𝒮 model lem second-hartogs using ( carrier; relation; order; base; base-positive )
  module Generic = K11.CountableRegularOpen.FromZFC.AtOrder 𝒮 model lem enumeration covers
    Cohen.carrier Cohen.relation Cohen.carrier Cohen.order Cohen.base Cohen.base-positive using ( poset-filter; poset-generic )
  module Correspondence = Forcing.CohenQuotient.FromZFC.OnCardinal.AtGeneric
    𝒮 model lem second-hartogs Generic.poset-filter Generic.poset-generic using ( NotContinuumSentence; not-continuum-sentence; ordinaryZFC; module Boolean; module Poset; module Source )

  poset-model : ZFStructureₕ ℓ
  poset-model = Correspondence.Poset.structure

  boolean-model : ZFStructureₕ ℓ
  boolean-model = Correspondence.Boolean.structure

  poset-ordinary-zfc : Forcing.OrdinaryTheory.OrdinaryZFC poset-model
  poset-ordinary-zfc = Correspondence.Poset.ordinaryZFC

  boolean-ordinary-zfc : Forcing.OrdinaryTheory.OrdinaryZFC boolean-model
  boolean-ordinary-zfc = Correspondence.ordinaryZFC

  poset-not-continuum : Correspondence.Source.NotContinuumSentence
  poset-not-continuum = Correspondence.Source.not-continuum-sentence refl

  boolean-not-continuum : Correspondence.NotContinuumSentence
  boolean-not-continuum = Correspondence.not-continuum-sentence refl
