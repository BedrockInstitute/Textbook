{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure )

module Compatibility.CompilerInterface {ℓ} (𝒮 : ZFStructure ℓ) where

open import FOL.ZFStructure using ( module hPropStructure )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( module At; _^_ )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt )

open hPropStructure 𝒮
open At S id using ( _⊨_ )

module AtNames (B : S) (IsName : S → hProp ℓ) where

  Src : ℕ → Type ℓ
  Src k = Formula (⊥* {ℓ}) k

  Name : Type ℓ
  Name = Σ[ n ∈ S ] ⟨ IsName n ⟩

  Env : ℕ → Type ℓ
  Env k = Vec Name k

  codes : ∀ {k} → Env k → S ^ k
  codes [] = []
  codes (σ ∷ ν) = fst σ ∷ codes ν

  record Interp {k : ℕ} (φ : Src k) : Type (ℓ-suc ℓ) where
    field
      val     : Env k → Pt B
      code    : Formula S (suc (suc k))
      reading : (ν : Env k) (b : S)
              → ((b ∷ B ∷ codes ν) ⊨ code) ≡ (b ≈ˢ fst (val ν))
