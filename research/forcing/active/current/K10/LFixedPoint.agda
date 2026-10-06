{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K10.LFixedPoint {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import L.Axioms.Basic {ℓ} using ( hasUnionL )
open import L.Axioms.Full {ℓ} lem using ( hasSeparationL )
open import L.Axioms.Power {ℓ} lem using ( hasPowerL )
import K10.DefinableFixedPoint

module Operations = K10.DefinableFixedPoint.WithOperations 𝒮ʟ
  hasSeparationL hasUnionL hasPowerL
