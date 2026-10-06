{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.FormulaForcingClauses {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; Term; var; _∧̇_; _∨̇_; _⇒̇_; ¬̇_; ⊥̇; ∀̇_; ∃̇_; _∈̇_; ∀̇∈; ∃̇∈ )
open import Forcing.FormulaCode 𝒮 using ( negCode; allCode )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.RegularOpenSyntax 𝒮 using ( Neg )
import Forcing.FormulaCode

open hPropView 𝒮

module AtParameters (B R z : S) where

  module Codes = Forcing.FormulaCode.Parameters 𝒮 B R z using ( all-reading; empty-constants; neg-reading; module WithConstants )

  N : (S → hProp ℓ) → S → hProp ℓ
  N = Neg B R z

  module WithConstants {κ} (K : Type κ) (ι : K → S) where

    module Compiled = Codes.WithConstants K ι
    open Compiled using ( Forces; forceCode; weaken )

    opaque
     unfolding Forces
     conjunction-reading : ∀ {n} (φ ψ : Formula K n) (γ : Vec S n) (p : S)
       → Forces (φ ∧̇ ψ) γ p ≡ (Forces φ γ p ⊓ Forces ψ γ p)
     conjunction-reading φ ψ γ p = refl

     implication-reading : ∀ {n} (φ ψ : Formula K n) (γ : Vec S n) (p : S)
       → Forces (φ ⇒̇ ψ) γ p ≡ N (λ q → Forces φ γ q ⊓ N (Forces ψ γ) q) p
     implication-reading φ ψ γ p = Codes.neg-reading (forceCode φ ∧̇ negCode (forceCode ψ)) γ p
       ∙ cong (λ P → N (λ q → Forces φ γ q ⊓ P q) p)
         (funExt (Codes.neg-reading (forceCode ψ) γ))

     disjunction-reading : ∀ {n} (φ ψ : Formula K n) (γ : Vec S n) (p : S)
       → Forces (φ ∨̇ ψ) γ p ≡ N (λ q → N (Forces φ γ) q ⊓ N (Forces ψ γ) q) p
     disjunction-reading φ ψ γ p = Codes.neg-reading (negCode (forceCode φ) ∧̇ negCode (forceCode ψ)) γ p
       ∙ cong (λ P → N P p) (funExt (λ q → cong₂ _⊓_
         (Codes.neg-reading (forceCode φ) γ q) (Codes.neg-reading (forceCode ψ) γ q)))

     negative-reading : ∀ {n} (φ : Formula K n) (γ : Vec S n) (p : S)
       → Forces (¬̇ φ) γ p ≡ N (Forces φ γ) p
     negative-reading φ γ p = implication-reading φ ⊥̇ γ p
       ∙ cong (λ P → N P p) (funExt drop-false-negative)
       where
       drop-false-negative : (q : S) → (Forces φ γ q ⊓ N (λ r → ⊥ {ℓ}) q) ≡ Forces φ γ q
       drop-false-negative q = ⇔toPath fst (λ h → h , λ r hr impossible → impossible)

     universal-reading : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) (p : S)
       → Forces (∀̇ φ) γ p ≡ (∀[ x ∶ S ] Name B x ⇒ Forces φ (x ∷ γ) p)
     universal-reading φ γ p = Codes.all-reading (forceCode φ) γ p

     existential-reading : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) (p : S)
       → Forces (∃̇ φ) γ p ≡ N (λ q → ∀[ x ∶ S ] Name B x ⇒ N (Forces φ (x ∷ γ)) q) p
     existential-reading φ γ p = Codes.neg-reading (allCode (negCode (forceCode φ))) γ p
       ∙ cong (λ P → N P p) (funExt (λ q → Codes.all-reading (negCode (forceCode φ)) γ q
         ∙ cong (λ P → ∀[ x ∶ S ] Name B x ⇒ P x)
           (funExt (λ x → Codes.neg-reading (forceCode φ) (x ∷ γ) q))))

     existential-duality : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) (p : S)
       → Forces (∃̇ φ) γ p ≡ Forces (¬̇ (∀̇ (¬̇ φ))) γ p
     existential-duality φ γ p = existential-reading φ γ p ∙ sym
       (negative-reading (∀̇ (¬̇ φ)) γ p
         ∙ cong (λ P → N P p) (funExt (λ q → universal-reading (¬̇ φ) γ q
           ∙ cong (λ P → ∀[ x ∶ S ] Name B x ⇒ P x)
             (funExt (λ x → negative-reading φ (x ∷ γ) q)))))


    bounded-universal-reading : ∀ {n} (t : Term K n) (φ : Formula K (suc n)) (γ : Vec S n) (p : S)
      → Forces (∀̇∈ t φ) γ p ≡ Forces (∀̇ ((var zero ∈̇ weaken t) ⇒̇ φ)) γ p
    bounded-universal-reading t φ = Compiled.code-forces (∀̇∈ t φ) (∀̇ ((var zero ∈̇ weaken t) ⇒̇ φ)) refl

    bounded-existential-reading : ∀ {n} (t : Term K n) (φ : Formula K (suc n)) (γ : Vec S n) (p : S)
      → Forces (∃̇∈ t φ) γ p ≡ Forces (∃̇ ((var zero ∈̇ weaken t) ∧̇ φ)) γ p
    bounded-existential-reading t φ = Compiled.code-forces (∃̇∈ t φ) (∃̇ ((var zero ∈̇ weaken t) ∧̇ φ)) refl
