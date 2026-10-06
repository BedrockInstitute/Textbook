{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K14.LCohenHistoricalSemantics {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import L.Axioms.Basic {ℓ} using ( regularityL )
open import FOL.ZFStructure using ( module hPropView )
open import Forcing.BooleanAlgebra 𝒮ʟ using ( Pt )
import K14.LCohenGround
import K14.LCohenHistoricalPresentation
import Forcing.FormulaLawAlignment
import Forcing.FormulaEvaluatorAlignment

open hPropView 𝒮ʟ
private module Ground = K14.LCohenGround lem using ( B; R; complement; complete; ground; lattice; reading )
private module Names = K14.LCohenHistoricalPresentation lem using ( boolean-name-agreement; module BooleanNames )
private module Interpretation = Forcing.FormulaLawAlignment.FromZFC.AtAlgebra 𝒮ʟ Ground.ground lem Ground.B Ground.lattice Ground.complement Ground.complete Ground.R Ground.reading using ( module AtNames; module Atomic )

module Values = Interpretation.AtNames Names.BooleanNames.Old.IsName Names.boolean-name-agreement using ( laws; value; module Interface )
module Historical = Forcing.FormulaEvaluatorAlignment.FromZFC.AtAlgebra.AtNames 𝒮ʟ Ground.ground lem regularityL Ground.B Ground.lattice Ground.complement Ground.complete Ground.R Ground.reading Names.BooleanNames.Old.IsName Names.boolean-name-agreement

value : ∀ {n} → Values.Interface.Src n → Values.Interface.Env n → Pt Ground.B
value = Values.value

abstract
  laws : Values.Interface.AtValues.InterpLaws Interpretation.Atomic.equality Interpretation.Atomic.membership value
  laws = Values.laws
