{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.BoundedConstantMapping {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import Forcing.BoundedFunctionSyntax 𝒮 using ( boundedFunctionAt; boundedInjectionAt )
open import Forcing.OrdinalCriteria 𝒮 using ( boundedOrdinalAt )

function-mapping : ∀ {κ κ'} {K : Type κ} {K' : Type κ'} (f : K → K')
  → ∀ {n} (A D F : Fin n)
  → mapFo f (boundedFunctionAt A D F) ≡ boundedFunctionAt {K = K'} A D F
function-mapping f A D F = refl

injection-mapping : ∀ {κ κ'} {K : Type κ} {K' : Type κ'} (f : K → K')
  → ∀ {n} (A D F : Fin n)
  → mapFo f (boundedInjectionAt A D F) ≡ boundedInjectionAt {K = K'} A D F
injection-mapping f A D F = refl

ordinal-mapping : ∀ {κ κ'} {K : Type κ} {K' : Type κ'} (f : K → K')
  → ∀ {n} (A : Fin n)
  → mapFo f (boundedOrdinalAt A) ≡ boundedOrdinalAt {K = K'} A
ordinal-mapping f A = refl
