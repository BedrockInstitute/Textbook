{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.OrdinalPairSyntax {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _∧̇_; _∨̇_; ∃̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.Coding 𝒮 using ( KPair; kPairAt )
open import Forcing.Stable using ( _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

Maximum : S → S → S → Ω♯ (ℓ-suc ℓ)
Maximum a b m = ((m ≈ˢ a) ∧̃ ((b ≈ˢ a) ∨̄ (b ∈ˢ a)))
  ∨̄ ((m ≈ˢ b) ∧̃ (a ∈ˢ b))

Lex : S → S → Ω♯ (ℓ-suc ℓ) → Ω♯ (ℓ-suc ℓ)
Lex a b P = (a ∈ˢ b) ∨̄ ((a ≈ˢ b) ∧̃ P)

CanonicalLess : S → S → Ω♯ (ℓ-suc ℓ)
CanonicalLess p q = ∃̄[ a ∶ S ] ∃̄[ b ∶ S ] ∃̄[ c ∶ S ] ∃̄[ d ∶ S ]
  ∃̄[ m ∶ S ] ∃̄[ n ∶ S ] KPair p a b ∧̃ (KPair q c d ∧̃
    (Maximum a b m ∧̃ (Maximum c d n ∧̃ Lex m n (Lex a c (b ∈ˢ d)))))

First : S → S → Ω♯ (ℓ-suc ℓ)
First p a = ∃̄[ b ∶ S ] KPair p a b

Second : S → S → Ω♯ (ℓ-suc ℓ)
Second p b = ∃̄[ a ∶ S ] KPair p a b

PairMaximum : S → S → Ω♯ (ℓ-suc ℓ)
PairMaximum p m = ∃̄[ a ∶ S ] ∃̄[ b ∶ S ] KPair p a b ∧̃ Maximum a b m

maximumAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Formula K n
maximumAt a b m = ((var m ≐ var a) ∧̇ ((var b ≐ var a) ∨̇ (var b ∈̇ var a)))
  ∨̇ ((var m ≐ var b) ∧̇ (var a ∈̇ var b))

lexAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Formula K n → Formula K n
lexAt a b φ = (var a ∈̇ var b) ∨̇ ((var a ≐ var b) ∧̇ φ)

private
  liftSix : ∀ {n} → Fin n → Fin (6 + n)
  liftSix i = suc (suc (suc (suc (suc (suc i)))))

canonicalAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Formula K n
canonicalAt p q = ∃̇ (∃̇ (∃̇ (∃̇ (∃̇ (∃̇
  (kPairAt (liftSix p) (suc (suc (suc (suc (suc zero))))) (suc (suc (suc (suc zero)))) ∧̇
  (kPairAt (liftSix q) (suc (suc (suc zero))) (suc (suc zero)) ∧̇
  (maximumAt (suc (suc (suc (suc (suc zero))))) (suc (suc (suc (suc zero)))) (suc zero) ∧̇
  (maximumAt (suc (suc (suc zero))) (suc (suc zero)) zero ∧̇
    lexAt (suc zero) zero
      (lexAt (suc (suc (suc (suc (suc zero))))) (suc (suc (suc zero)))
        (var (suc (suc (suc (suc zero)))) ∈̇ var (suc (suc zero)))))))))))))

firstAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Formula K n
firstAt p a = ∃̇ kPairAt (suc p) (suc a) zero

secondAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Formula K n
secondAt p b = ∃̇ kPairAt (suc p) zero (suc b)

pairMaximumAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Formula K n
pairMaximumAt p m = ∃̇ (∃̇
  (kPairAt (suc (suc p)) (suc zero) zero ∧̇ maximumAt (suc zero) zero (suc (suc m))))

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  open At K ι using ( _⊨_ )

  maximum-reading : ∀ {n} (a b m : Fin n) (γ : Vec S n)
    → (γ ⊨ maximumAt a b m) ≡ Maximum (lookup a γ) (lookup b γ) (lookup m γ)
  maximum-reading a b m γ = Ω♯≡ (λ h → h) (λ h → h)

  canonical-reading : ∀ {n} (p q : Fin n) (γ : Vec S n)
    → (γ ⊨ canonicalAt p q) ≡ CanonicalLess (lookup p γ) (lookup q γ)
  canonical-reading p q γ = Ω♯≡ (λ h → h) (λ h → h)

  first-reading : ∀ {n} (p a : Fin n) (γ : Vec S n)
    → (γ ⊨ firstAt p a) ≡ First (lookup p γ) (lookup a γ)
  first-reading p a γ = Ω♯≡ (λ h → h) (λ h → h)

  second-reading : ∀ {n} (p b : Fin n) (γ : Vec S n)
    → (γ ⊨ secondAt p b) ≡ Second (lookup p γ) (lookup b γ)
  second-reading p b γ = Ω♯≡ (λ h → h) (λ h → h)

  pair-maximum-reading : ∀ {n} (p m : Fin n) (γ : Vec S n)
    → (γ ⊨ pairMaximumAt p m) ≡ PairMaximum (lookup p γ) (lookup m γ)
  pair-maximum-reading p m γ = Ω♯≡ (λ h → h) (λ h → h)
