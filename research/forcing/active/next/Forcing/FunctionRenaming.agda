{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.FunctionRenaming {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.Syntax using ( Formula )
open import FOL.Manipulation.Renaming using ( renameFo )
open import Forcing.Coding 𝒮 using ( kPairAt; entryAt )
open import Forcing.FunctionSyntax 𝒮 using ( functionAt; injectionAt )

abstract
  pair-renaming : ∀ {κ} {K : Type κ} {n m} (ρ : Fin n → Fin m) (a x y : Fin n)
    → renameFo ρ (kPairAt {K = K} a x y) ≡ kPairAt (ρ a) (ρ x) (ρ y)
  pair-renaming ρ a x y = refl

  entry-renaming : ∀ {κ} {K : Type κ} {n m} (ρ : Fin n → Fin m) (x y F : Fin n)
    → renameFo ρ (entryAt {K = K} x y F) ≡ entryAt (ρ x) (ρ y) (ρ F)
  entry-renaming ρ x y F = refl

  function-renaming : ∀ {κ} {K : Type κ} {n m} (ρ : Fin n → Fin m) (A D F : Fin n)
    → renameFo ρ (functionAt {K = K} A D F) ≡ functionAt (ρ A) (ρ D) (ρ F)
  function-renaming ρ A D F = refl

  injection-renaming : ∀ {κ} {K : Type κ} {n m} (ρ : Fin n → Fin m) (A D F : Fin n)
    → renameFo ρ (injectionAt {K = K} A D F) ≡ injectionAt (ρ A) (ρ D) (ρ F)
  injection-renaming ρ A D F = refl
