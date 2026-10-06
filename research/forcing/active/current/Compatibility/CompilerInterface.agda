{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Compatibility.CompilerInterface {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( module At )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt )

open hPropView 𝒮
open At S id using ( _⊨_ )

module AtNames (B : S) (IsName : S → hProp ℓ) where

  Src : ℕ → Type ℓ
  Src k = Formula (⊥* {ℓ}) k

  Name : Type ℓ
  Name = Σ[ n ∶ S ] ⟨ IsName n ⟩

  Env : ℕ → Type ℓ
  Env k = Vec Name k

  codes : ∀ {k} → Env k → Vec S k
  codes [] = []
  codes (σ ∷ ν) = fst σ ∷ codes ν

  record Interp {k : ℕ} (φ : Src k) : Type (ℓ-suc ℓ) where
    field
      val     : Env k → Pt B
      code    : Formula S (suc (suc k))
      reading : (ν : Env k) (b : S)
              → ((b ∷ B ∷ codes ν) ⊨ code) ≡ (b ≈ˢ fst (val ν))
