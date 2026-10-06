{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K14.LCohenHistoricalCompiler {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import L.Constructible {ℓ} using ( 𝒮ʟ )
import K14.LCohenGround
import K14.LCohenHistoricalPresentation
import Forcing.FormulaCompilerAlignment

private module Ground = K14.LCohenGround lem using ( B; R; complement; complete; ground; lattice; reading )
private module Names = K14.LCohenHistoricalPresentation lem using ( boolean-name-agreement; module BooleanNames )
module Compiler = Forcing.FormulaCompilerAlignment.FromZFC.AtAlgebra.AtNames 𝒮ʟ Ground.ground lem Ground.B Ground.lattice Ground.complement Ground.complete Ground.R Ground.reading Names.BooleanNames.Old.IsName Names.boolean-name-agreement using ( codeOf; describes; interp; laws; value )

open Compiler public using ( interp; value; codeOf; describes; laws )
