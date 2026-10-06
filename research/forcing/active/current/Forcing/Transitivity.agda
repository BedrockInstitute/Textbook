{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.Transitivity {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; _∈̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 using ( module At )

open hPropView 𝒮 hiding ( Transitive )
Transitive : S → hProp ℓ
Transitive A = ∀[ x ∶ S ] (x ∈ˢ A) ⇒ (∀[ y ∶ S ] (y ∈ˢ x) ⇒ (y ∈ˢ A))

transitiveAt : ∀ {κ} {K : Type κ} {n} → Fin n → Formula K n
transitiveAt A = ∀̇∈ (var A) (∀̇∈ (var zero) (var zero ∈̇ var (suc (suc A))))

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  open At K ι using ( _⊨_ )

  transitive-reading : ∀ {n} (A : Fin n) (γ : Vec S n)
    → (γ ⊨ transitiveAt A) ≡ Transitive (lookup A γ)
  transitive-reading A γ = refl
