{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Point {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import Forcing.Generic 𝒮 using ( Generic )
open ZFStructure 𝒮 using ( S )

record Point (B R z : S) : Type (ℓ-suc (ℓ-suc ℓ)) where
  constructor mkPoint
  field
    U       : S → Ω♯⁺ ℓ
    generic : Generic B R z U
