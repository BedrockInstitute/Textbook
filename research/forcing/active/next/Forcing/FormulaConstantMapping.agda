{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.FormulaConstantMapping {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( module Connectives )
open import FOL.Syntax using ( Formula; Term; con; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Manipulation.ConstantMapping using ( mapTm; mapFo )
open import Forcing.FormulaCode 𝒮 using ( negCode; impCode; allCode )
import Forcing.FormulaCode

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}

module AtParameters (B R z : S) where

  private module Codes = Forcing.FormulaCode.Parameters 𝒮 B R z using ( Code; module WithConstants )

  module WithConstants {κ} (K : Type κ) where

    abstract
      interpretation-agreement : (ι ν : K → S) → ((c : K) → ι c ≡ ν c)
        → ∀ {n} (φ : Formula K n) (γ : Vec S n) (p : S)
        → Codes.WithConstants.Forces K ι φ γ p ≡ Codes.WithConstants.Forces K ν φ γ p
      interpretation-agreement ι ν agree φ γ p = cong
        (λ j → Codes.WithConstants.Forces K j φ γ p) (funExt agree)

  module Along {κ κ'} (K : Type κ) (K' : Type κ') (f : K → K') (ι : K' → S) where

    module Source = Codes.WithConstants K (λ c → ι (f c)) using ( Forces; eqCode; forceCode; memCode; weaken; code-reading )
    module Target = Codes.WithConstants K' ι using ( Forces; eqCode; forceCode; memCode; weaken; code-reading )

    private
      membership-code : ∀ {n} (t u : Term K n)
        → Target.memCode (mapTm f t) (mapTm f u) ≡ Source.memCode t u
      membership-code (con a) (con b) = refl
      membership-code (con a) (var j) = refl
      membership-code (var i) (con b) = refl
      membership-code (var i) (var j) = refl

      equality-code : ∀ {n} (t u : Term K n)
        → Target.eqCode (mapTm f t) (mapTm f u) ≡ Source.eqCode t u
      equality-code (con a) (con b) = refl
      equality-code (con a) (var j) = refl
      equality-code (var i) (con b) = refl
      equality-code (var i) (var j) = refl

      weakened-membership : ∀ {n} (t : Term K n)
        → Target.memCode (var zero) (Target.weaken (mapTm f t))
          ≡ Source.memCode (var zero) (Source.weaken t)
      weakened-membership (con a) = refl
      weakened-membership (var i) = refl

    abstract
      code-mapping : ∀ {n} (φ : Formula K n)
        → Target.forceCode (mapFo f φ) ≡ Source.forceCode φ
      code-mapping (t ∈̇ u) = membership-code t u
      code-mapping (t ≐ u) = equality-code t u
      code-mapping (φ ∧̇ ψ) = cong₂ _∧̇_ (code-mapping φ) (code-mapping ψ)
      code-mapping (φ ∨̇ ψ) = cong negCode
        (cong₂ _∧̇_ (cong negCode (code-mapping φ)) (cong negCode (code-mapping ψ)))
      code-mapping (φ ⇒̇ ψ) = cong₂ impCode (code-mapping φ) (code-mapping ψ)
      code-mapping ⊥̇ = refl
      code-mapping (∃̇ φ) = cong negCode (cong allCode (cong negCode (code-mapping φ)))
      code-mapping (∀̇ φ) = cong allCode (code-mapping φ)
      code-mapping (∀̇∈ t φ) = cong allCode (cong₂ impCode (weakened-membership t) (code-mapping φ))
      code-mapping (∃̇∈ t φ) = cong negCode (cong allCode (cong negCode
        (cong₂ _∧̇_ (weakened-membership t) (code-mapping φ))))

      forcing-mapping : ∀ {n} (φ : Formula K n) (γ : Vec S n) (p : S)
        → Target.Forces (mapFo f φ) γ p ≡ Source.Forces φ γ p
      forcing-mapping φ γ p = sym (Target.code-reading (mapFo f φ) γ p)
        ∙ cong (λ C → Codes.Code C γ p) (code-mapping φ) ∙ Source.code-reading φ γ p
