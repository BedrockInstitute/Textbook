{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.FiniteSets {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; ∃̇_ )
open import FOL.Semantics 𝒮 using ( module At )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE; cardinalLEAt )

open hPropView 𝒮
open At S id using ( _⊨_ )

Finite : S → S → hProp ℓ
Finite ω A = ∃[ n ∶ S ] (n ∈ˢ ω) ⊓ CardinalLE A n

finiteAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Formula K n
finiteAt ω A = ∃̇ ((var zero ∈̇ var (suc ω)) ∧̇ cardinalLEAt (suc A) zero)

finite-reading : ∀ {n} (ω A : Fin n) (γ : Vec S n)
  → (γ ⊨ finiteAt ω A) ≡ Finite (lookup ω γ) (lookup A γ)
finite-reading ω A γ = refl

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  open At K ι using () renaming ( _⊨_ to _⊨ᵏ_ )

  finite-constant-reading : ∀ {n} (ω A : Fin n) (γ : Vec S n)
    → (γ ⊨ᵏ finiteAt ω A) ≡ Finite (lookup ω γ) (lookup A γ)
  finite-constant-reading ω A γ = refl
