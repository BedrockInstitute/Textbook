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

private module Existing = K11.LCohen {ℓ} lem

private module Correspondence = Forcing.CohenQuotient.FromZFC.OnCardinal.AtGeneric Existing.Ground.structure Existing.Theory.ordinaryZFC lem Existing.second-hartogs Existing.Generic.filter Existing.Generic.generic using ( ordinaryZFC; not-continuum-sentence; equivalence )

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

not-continuum : ⟨ FOL.Semantics.At._⊨_ model ⊥₀ ⊥₀-rec [] (Forcing.Continuum.notContinuumSentence model) ⟩
not-continuum = Correspondence.not-continuum-sentence canonical-second
