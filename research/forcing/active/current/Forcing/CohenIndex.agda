{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CohenIndex {ℓ} (𝒮 : ZFStructure ℓ) where

open import FOL.ZFStructure using ( module hPropStructure )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryHartogs

open hPropStructure 𝒮 using ( S )

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model using ( ω )
  private module Hartogs = Forcing.OrdinaryHartogs.FromZFC 𝒮 model lem using ( hartogs )

  opaque
    second-hartogs : S
    second-hartogs = Hartogs.hartogs (Hartogs.hartogs Naturals.ω)

  opaque
    unfolding second-hartogs

    second-hartogs-reading : second-hartogs ≡ Hartogs.hartogs (Hartogs.hartogs Naturals.ω)
    second-hartogs-reading i = second-hartogs
