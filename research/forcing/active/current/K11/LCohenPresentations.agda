{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K11.LCohenPresentations {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )
import FOL.Semantics
import Forcing.OrdinaryTheory
import Forcing.Continuum
import Forcing.CohenNotCH
import K11.LCohen
import Forcing.CohenQuotient

private module Existing = K11.LCohen {ℓ} lem using ( first-hartogs-reading; second-hartogs; second-hartogs-reading; module Generic; module Ground; module Theory )

module Correspondence = Forcing.CohenQuotient.FromZFC.OnCardinal.AtGeneric Existing.Ground.structure Existing.Theory.ordinaryZFC lem Existing.second-hartogs Existing.Generic.filter Existing.Generic.generic using ( NotContinuumSentence; ordinaryZFC; not-continuum-sentence; equivalence )

model : ZFStructureₕ (ℓ-suc ℓ)
model = Forcing.CohenQuotient.FromZFC.OnCardinal.AtGeneric.Boolean.structure
  Existing.Ground.structure Existing.Theory.ordinaryZFC lem Existing.second-hartogs
  Existing.Generic.filter Existing.Generic.generic

ordinaryZFC : Forcing.OrdinaryTheory.OrdinaryZFC model
ordinaryZFC = Correspondence.ordinaryZFC

private
  canonical-second : Existing.second-hartogs
    ≡ Forcing.CohenNotCH.FromZFC.second-hartogs Existing.Ground.structure Existing.Theory.ordinaryZFC lem
  canonical-second = Existing.second-hartogs-reading
    ∙ cong Existing.Theory.Hartogs.hartogs Existing.first-hartogs-reading

not-continuum : Correspondence.NotContinuumSentence
not-continuum = Correspondence.not-continuum-sentence canonical-second
