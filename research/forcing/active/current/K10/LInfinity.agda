{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K10.LInfinity {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import FOL.ZFStructure using ( module hPropStructure )
open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import L.Axioms.Numerals {ℓ} using ( numeralL; numeralL-zero; numeralL-suc )
open import L.Axioms.Infinity {ℓ} lem using ( ωʟ; ω-specL )
import Forcing.Infinity

open hPropStructure 𝒮ʟ
private module Infinity = Forcing.Infinity 𝒮ʟ
private module Chain = Infinity.WithChain (λ x y equal → Σ≡Prop (λ _ → squash₁) equal) (λ x y path → cong fst path) numeralL numeralL-zero numeralL-suc ωʟ ω-specL

hasInfinity : Infinity.HasInfinity
hasInfinity = Chain.hasInfinity
