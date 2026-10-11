{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.NameRoundtripSyntax {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( module Connectives )
open import FOL.Syntax using ( Formula; var; _∈̇_; _⇒̇_; ∀̇_ )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import Forcing.Coding 𝒮 using ( unary; unary-reading )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce; eqForceAt )
open import Forcing.Names 𝒮 using ( Name; nameAt )
open import Forcing.NameMapSyntax 𝒮 using ( Mapped; mappedAt )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open At S id using ( _⊨_ )

Roundtrip : (B R z K J x : S) → Ω♯⁺ ℓ
Roundtrip B R z K J x = ∀̃[ p ∶ S ] ∀̃[ m ∶ S ] ∀̃[ t ∶ S ]
  Name B x ⇒̃ ((p ∈ˢ B) ⇒̃ (Mapped J x m ⇒̃ (Mapped K m t ⇒̃ EqForce B R z p t x)))

private
  shift₃ : ∀ {n} → Fin n → Fin (suc (suc (suc n)))
  shift₃ i = suc (suc (suc i))

  i₀ i₁ i₂ : ∀ {n} → Fin (suc (suc (suc n)))
  i₀ = zero
  i₁ = suc zero
  i₂ = suc (suc zero)

roundtripAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
roundtripAt B R z K J x = ∀̇ (∀̇ (∀̇
  (nameAt (shift₃ B) (shift₃ x) ⇒̇ ((var i₂ ∈̇ var (shift₃ B)) ⇒̇
    (mappedAt (shift₃ J) (shift₃ x) i₁ ⇒̇ (mappedAt (shift₃ K) i₁ i₀ ⇒̇
      eqForceAt (shift₃ B) (shift₃ R) (shift₃ z) i₂ i₀ (shift₃ x)))))))

private
  j₀ j₁ j₂ j₃ j₄ j₅ : Fin 6
  j₀ = zero
  j₁ = suc zero
  j₂ = suc (suc zero)
  j₃ = suc (suc (suc zero))
  j₄ = suc (suc (suc (suc zero)))
  j₅ = suc (suc (suc (suc (suc zero))))

roundtripFormula : (B R z K J : S) → Formula S 1
roundtripFormula B R z K J = unary (roundtripAt j₁ j₂ j₃ j₄ j₅ j₀) (B ∷ R ∷ z ∷ K ∷ J ∷ [])

roundtrip-reading : (B R z K J x : S)
  → ((x ∷ []) ⊨ roundtripFormula B R z K J) ≡ Roundtrip B R z K J x
roundtrip-reading B R z K J x = unary-reading (roundtripAt j₁ j₂ j₃ j₄ j₅ j₀)
  (B ∷ R ∷ z ∷ K ∷ J ∷ []) x
