{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Compatibility.CompilerInterface {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; module Connectives )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open At S id using ( _⊨_ )

module AtNames (B : S) (IsName : S → Ω♯⁺ ℓ) where

  Src : ℕ → Type ℓ
  Src k = Formula (⊥* {ℓ}) k

  Name : Type (ℓ-suc ℓ)
  Name = Σ[ n ∶ S ] ⟨ IsName n ⟩♯

  Env : ℕ → Type (ℓ-suc ℓ)
  Env k = Vec Name k

  codes : ∀ {k} → Env k → Vec S k
  codes [] = []
  codes (σ ∷ ν) = fst σ ∷ codes ν

  record Interp {k : ℕ} (φ : Src k) : Type (ℓ-suc (ℓ-suc ℓ)) where
    field
      val     : Env k → Pt B
      code    : Formula S (suc (suc k))
      reading : (ν : Env k) (b : S)
              → ((b ∷ B ∷ codes ν) ⊨ code) ≡ (b ≈ˢ fst (val ν))
