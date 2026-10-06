{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.FunctionSyntax {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _∧̇_; _⇒̇_; ∃̇_; ∀̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 using ( module At )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt; kPairAt )
open import Forcing.RecursionSyntax 𝒮 using ( Coverage )

open hPropView 𝒮
open At S id using ( _⊨_ )

Relation : S → S → S → hProp ℓ
Relation A B F = ∀[ p ∶ S ] (p ∈ˢ F) ⇒
  (∃[ x ∶ S ] ∃[ y ∶ S ] (x ∈ˢ A) ⊓ ((y ∈ˢ B) ⊓ KPair p x y))

Functional : S → hProp ℓ
Functional F = ∀[ x ∶ S ] ∀[ s ∶ S ] ∀[ t ∶ S ]
  (Entry x s F ⊓ Entry x t F) ⇒ (s ≈ˢ t)

Function : S → S → S → hProp ℓ
Function A B F = Relation A B F ⊓ (Coverage F A ⊓ Functional F)

Injective : S → hProp ℓ
Injective F = ∀[ x ∶ S ] ∀[ y ∶ S ] ∀[ t ∶ S ]
  (Entry x t F ⊓ Entry y t F) ⇒ (x ≈ˢ y)

Injection : S → S → S → hProp ℓ
Injection A B F = Function A B F ⊓ Injective F

Surjective : S → S → S → hProp ℓ
Surjective A B F = ∀[ y ∶ S ] (y ∈ˢ B) ⇒ (∃[ x ∶ S ] (x ∈ˢ A) ⊓ Entry x y F)

CardinalLE : S → S → hProp ℓ
CardinalLE A B = ∃[ F ∶ S ] Injection A B F

relationAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Formula K n
relationAt A B F = ∀̇∈ (var F) (∃̇ (∃̇
  ((var (suc zero) ∈̇ var (suc (suc (suc A))))
    ∧̇ ((var zero ∈̇ var (suc (suc (suc B)))) ∧̇ kPairAt (suc (suc zero)) (suc zero) zero))))

functionalAt : ∀ {κ} {K : Type κ} {n} → Fin n → Formula K n
functionalAt F = ∀̇ (∀̇ (∀̇ ((entryAt (suc (suc zero)) (suc zero) (suc (suc (suc F)))
  ∧̇ entryAt (suc (suc zero)) zero (suc (suc (suc F)))) ⇒̇ (var (suc zero) ≐ var zero))))

functionAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Formula K n
functionAt A B F = relationAt A B F ∧̇
  ((∀̇∈ (var A) (∃̇ (entryAt (suc zero) zero (suc (suc F))))) ∧̇ functionalAt F)

injectiveAt : ∀ {κ} {K : Type κ} {n} → Fin n → Formula K n
injectiveAt F = ∀̇ (∀̇ (∀̇ ((entryAt (suc (suc zero)) zero (suc (suc (suc F)))
  ∧̇ entryAt (suc zero) zero (suc (suc (suc F)))) ⇒̇ (var (suc (suc zero)) ≐ var (suc zero)))))

injectionAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Formula K n
injectionAt A B F = functionAt A B F ∧̇ injectiveAt F

surjectiveAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Formula K n
surjectiveAt A B F = ∀̇∈ (var B) (∃̇
  ((var zero ∈̇ var (suc (suc A))) ∧̇ entryAt zero (suc zero) (suc (suc F))))

cardinalLEAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Formula K n
cardinalLEAt A B = ∃̇ (injectionAt (suc A) (suc B) zero)

function-reading : ∀ {n} (A B F : Fin n) (γ : Vec S n)
  → (γ ⊨ functionAt A B F) ≡ Function (lookup A γ) (lookup B γ) (lookup F γ)
function-reading A B F γ = refl

injection-reading : ∀ {n} (A B F : Fin n) (γ : Vec S n)
  → (γ ⊨ injectionAt A B F) ≡ Injection (lookup A γ) (lookup B γ) (lookup F γ)
injection-reading A B F γ = refl

surjective-reading : ∀ {n} (A B F : Fin n) (γ : Vec S n)
  → (γ ⊨ surjectiveAt A B F) ≡ Surjective (lookup A γ) (lookup B γ) (lookup F γ)
surjective-reading A B F γ = refl

cardinal-reading : ∀ {n} (A B : Fin n) (γ : Vec S n)
  → (γ ⊨ cardinalLEAt A B) ≡ CardinalLE (lookup A γ) (lookup B γ)
cardinal-reading A B γ = refl

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  open At K ι using () renaming ( _⊨_ to _⊨ᵏ_ )

  function-constant-reading : ∀ {n} (A B F : Fin n) (γ : Vec S n)
    → (γ ⊨ᵏ functionAt A B F) ≡ Function (lookup A γ) (lookup B γ) (lookup F γ)
  function-constant-reading A B F γ = refl

  injection-constant-reading : ∀ {n} (A B F : Fin n) (γ : Vec S n)
    → (γ ⊨ᵏ injectionAt A B F) ≡ Injection (lookup A γ) (lookup B γ) (lookup F γ)
  injection-constant-reading A B F γ = refl

  surjective-constant-reading : ∀ {n} (A B F : Fin n) (γ : Vec S n)
    → (γ ⊨ᵏ surjectiveAt A B F) ≡ Surjective (lookup A γ) (lookup B γ) (lookup F γ)
  surjective-constant-reading A B F γ = refl

  cardinal-constant-reading : ∀ {n} (A B : Fin n) (γ : Vec S n)
    → (γ ⊨ᵏ cardinalLEAt A B) ≡ CardinalLE (lookup A γ) (lookup B γ)
  cardinal-constant-reading A B γ = refl
