{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.RegularOpenSyntax {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( Ω♯≡ )
open import FOL.Syntax using ( Formula; Term; var; con; _∈̇_; _≐_; _∧̇_; _⇒̇_; ¬̇_; ⊥̇; ∀̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.AtomicSyntax 𝒮 using ( Below; belowAt )
open import Forcing.Coding 𝒮 using ( instantiate; instantiate-reading; Fits )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Neg : (B R z : S) → (S → Ω♯ (ℓ-suc ℓ)) → S → Ω♯ (ℓ-suc ℓ)
Neg B R z P p = ∀̃[ q ∶ S ] Below B R z q p ⇒̃ (P q ⇒̃ ⊥̃)

LowerSet : (B R z X : S) → Ω♯ (ℓ-suc ℓ)
LowerSet B R z X = ∀̃[ p ∶ S ] ∀̃[ q ∶ S ] (p ∈ˢ B)
  ⇒̃ (Below B R z q p ⇒̃ ((p ∈ˢ X) ⇒̃ (q ∈ˢ X)))

RegularSet : (B R z X : S) → Ω♯ (ℓ-suc ℓ)
RegularSet B R z X = LowerSet B R z X ∧̃ (∀̃[ p ∶ S ] Positive B z p
  ⇒̃ (Neg B R z (Neg B R z (λ q → q ∈ˢ X)) p ⇒̃ (p ∈ˢ X)))

positiveAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
positiveAt B z p = (var p ∈̇ var B) ∧̇ ¬̇ (var p ≐ var z)

positive-reading : ∀ {n} (B z p : Fin n) (γ : Vec S n)
  → (γ ⊨ positiveAt B z p) ≡ Positive (lookup B γ) (lookup z γ) (lookup p γ)
positive-reading B z p γ = Ω♯≡ (λ h → h) (λ h → h)

negativeAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
negativeAt B R z X p = ∀̇ (belowAt (suc B) (suc R) (suc z) zero (suc p)
  ⇒̇ ((var zero ∈̇ var (suc X)) ⇒̇ ⊥̇))

regularizeAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
regularizeAt B R z X p = ∀̇ (belowAt (suc B) (suc R) (suc z) zero (suc p)
  ⇒̇ (negativeAt (suc B) (suc R) (suc z) (suc X) zero ⇒̇ ⊥̇))

lowerAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Formula S n
lowerAt B R z X = ∀̇ (∀̇ ((var (suc zero) ∈̇ var (suc (suc B)))
  ⇒̇ (belowAt (suc (suc B)) (suc (suc R)) (suc (suc z)) zero (suc zero)
  ⇒̇ ((var (suc zero) ∈̇ var (suc (suc X))) ⇒̇ (var zero ∈̇ var (suc (suc X)))))))

regularAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Formula S n
regularAt B R z X = lowerAt B R z X ∧̇ (∀̇ (positiveAt (suc B) (suc z) zero
  ⇒̇ (regularizeAt (suc B) (suc R) (suc z) (suc X) zero
  ⇒̇ (var zero ∈̇ var (suc X)))))

negative-reading : ∀ {n} (B R z X p : Fin n) (γ : Vec S n)
  → (γ ⊨ negativeAt B R z X p)
    ≡ Neg (lookup B γ) (lookup R γ) (lookup z γ) (λ q → q ∈ˢ lookup X γ) (lookup p γ)
negative-reading B R z X p γ = Ω♯≡ (λ h → h) (λ h → h)

regularize-reading : ∀ {n} (B R z X p : Fin n) (γ : Vec S n)
  → (γ ⊨ regularizeAt B R z X p)
    ≡ Neg (lookup B γ) (lookup R γ) (lookup z γ)
      (Neg (lookup B γ) (lookup R γ) (lookup z γ) (λ q → q ∈ˢ lookup X γ)) (lookup p γ)
regularize-reading B R z X p γ = Ω♯≡ (λ h → h) (λ h → h)

regular-reading : ∀ {n} (B R z X : Fin n) (γ : Vec S n)
  → (γ ⊨ regularAt B R z X)
    ≡ RegularSet (lookup B γ) (lookup R γ) (lookup z γ) (lookup X γ)
regular-reading B R z X γ = Ω♯≡ (λ h → h) (λ h → h)

Principal : (B R z p r : S) → Ω♯ (ℓ-suc ℓ)
Principal B R z p r = Neg B R z (Neg B R z (λ s → Below B R z s p)) r

principalAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
principalAt B R z p r = ∀̇ (belowAt (suc B) (suc R) (suc z) zero (suc r)
  ⇒̇ ((∀̇ (belowAt (suc (suc B)) (suc (suc R)) (suc (suc z)) zero (suc zero)
    ⇒̇ (belowAt (suc (suc B)) (suc (suc R)) (suc (suc z)) zero (suc (suc p)) ⇒̇ ⊥̇))) ⇒̇ ⊥̇))

PrincipalGraph : (B R z p v : S) → Ω♯ (ℓ-suc ℓ)
PrincipalGraph B R z p v = ∀̃[ r ∶ S ]
  ((r ∈ˢ v) ⇒̃ (Positive B z r ∧̃ Principal B R z p r))
  ∧̃ ((Positive B z r ∧̃ Principal B R z p r) ⇒̃ (r ∈ˢ v))

principalGraphAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
principalGraphAt B R z p v = ∀̇ ((member ⇒̇ body) ∧̇ (body ⇒̇ member))
  where
  member = var zero ∈̇ var (suc v)
  body = positiveAt (suc B) (suc z) zero ∧̇ principalAt (suc B) (suc R) (suc z) (suc p) zero

principal-graph-reading : ∀ {n} (B R z p v : Fin n) (γ : Vec S n)
  → (γ ⊨ principalGraphAt B R z p v)
    ≡ PrincipalGraph (lookup B γ) (lookup R γ) (lookup z γ) (lookup p γ) (lookup v γ)
principal-graph-reading B R z p v γ = Ω♯≡ (λ h → h) (λ h → h)

module AtParameters (B R z : S) where

  private
    atFirst : ∀ {n} → Fin 1 → Term S (suc n)
    atFirst zero = var zero

    belowParameters : ∀ {n} → Fin n → Fin n → Fin 5 → Term S n
    belowParameters q p zero = con B
    belowParameters q p (suc zero) = con R
    belowParameters q p (suc (suc zero)) = con z
    belowParameters q p (suc (suc (suc zero))) = var q
    belowParameters q p (suc (suc (suc (suc zero)))) = var p

    below-fits : ∀ {n} (q p : Fin n) (γ : Vec S n)
      → Fits (belowParameters q p) γ (B ∷ R ∷ z ∷ lookup q γ ∷ lookup p γ ∷ [])
    below-fits q p γ zero = refl
    below-fits q p γ (suc zero) = refl
    below-fits q p γ (suc (suc zero)) = refl
    below-fits q p γ (suc (suc (suc zero))) = refl
    below-fits q p γ (suc (suc (suc (suc zero)))) = refl

  belowFormula : ∀ {n} → Fin n → Fin n → Formula S n
  belowFormula q p = instantiate (belowParameters q p)
    (belowAt zero (suc zero) (suc (suc zero)) (suc (suc (suc zero)))
      (suc (suc (suc (suc zero)))))

  below-formula-reading : ∀ {n} (q p : Fin n) (γ : Vec S n)
    → (γ ⊨ belowFormula q p) ≡ Below B R z (lookup q γ) (lookup p γ)
  below-formula-reading q p γ = instantiate-reading (belowParameters q p)
    (belowAt zero (suc zero) (suc (suc zero)) (suc (suc (suc zero)))
      (suc (suc (suc (suc zero)))))
    γ (B ∷ R ∷ z ∷ lookup q γ ∷ lookup p γ ∷ []) (below-fits q p γ)

  negativeFormula : Formula S 1 → Formula S 1
  negativeFormula φ = ∀̇ (belowFormula zero (suc zero)
    ⇒̇ (instantiate atFirst φ ⇒̇ ⊥̇))

  negative-formula-reading : (φ : Formula S 1) (p : S)
    → ((p ∷ []) ⊨ negativeFormula φ) ≡ Neg B R z (λ q → (q ∷ []) ⊨ φ) p
  negative-formula-reading φ p = cong (λ F → ∀̃[ q ∶ S ] F q) (funExt (λ q →
    cong₂ _⇒̃_ (below-formula-reading zero (suc zero) (q ∷ p ∷ []))
      (cong (_⇒̃ ⊥̃) (instantiate-reading atFirst φ
        (q ∷ p ∷ []) (q ∷ []) (λ { zero → refl })))))

  regularizeFormula : Formula S 1 → Formula S 1
  regularizeFormula φ = negativeFormula (negativeFormula φ)

  regularize-formula-reading : (φ : Formula S 1) (p : S)
    → ((p ∷ []) ⊨ regularizeFormula φ)
      ≡ Neg B R z (Neg B R z (λ q → (q ∷ []) ⊨ φ)) p
  regularize-formula-reading φ p = negative-formula-reading (negativeFormula φ) p
    ∙ cong (λ P → Neg B R z P p) (funExt (negative-formula-reading φ))
