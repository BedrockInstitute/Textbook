{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module K10.DefinableFixedPoint {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯⁺≡; ∣_∣♯; recΩ; module Connectives )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open At S id using ( _⊨_ )

module WithOperations
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃̃[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  module For (carrier : S) (operation : S → S → Ω♯⁺ ℓ)
    (postFormula : Formula S 1)
    (postReading : (a : S)
      → ((a ∷ []) ⊨ postFormula)
        ≡ (∀̃[ x ∶ S ] (x ∈ˢ a) ⇒̃ operation a x))
    (stepFormula : S → Formula S 1)
    (stepReading : (a x : S)
      → ((x ∷ []) ⊨ stepFormula a) ≡ operation a x)
    (monotone : (a b : S) → ⟨ a ⊆ˢ b ⟩♯
      → (x : S) → ⟨ operation a x ⟩♯ → ⟨ operation b x ⟩♯)
    (bounded : (a x : S) → ⟨ operation a x ⟩♯ → ⟨ x ∈ˢ carrier ⟩♯)
    where

    Postfixed : S → Ω♯⁺ ℓ
    Postfixed a = ∀̃[ x ∶ S ] (x ∈ˢ a) ⇒̃ operation a x

    subsets : S
    subsets = ℩ (power carrier)

    candidates : S
    candidates = ℩ (separate subsets postFormula)

    maximum : S
    maximum = ℩ (unite candidates)

    candidate-reading : (a : S)
      → (a ∈ˢ candidates) ≡ ((a ⊆ˢ carrier) ∧̃ Postfixed a)
    candidate-reading a = ℩-spec (separate subsets postFormula) a
      ∙ cong₂ _∧̃_ (℩-spec (power carrier) a) (postReading a)

    maximum-reading : (x : S)
      → (x ∈ˢ maximum) ≡ (∃̃[ a ∶ S ] (a ∈ˢ candidates) ∧̃ (x ∈ˢ a))
    maximum-reading = ℩-spec (unite candidates)

    contains-candidate : (a : S) → ⟨ a ∈ˢ candidates ⟩♯ → ⟨ a ⊆ˢ maximum ⟩♯
    contains-candidate a ha x hx = subst ⟨_⟩♯ (sym (maximum-reading x))
      ∣ a , ha , hx ∣♯

    maximum-bounded : ⟨ maximum ⊆ˢ carrier ⟩♯
    maximum-bounded x hx = recΩ (x ∈ˢ carrier)
      (λ { (a , ha , hxa) → fst (subst ⟨_⟩♯ (candidate-reading a) ha) x hxa })
      (subst ⟨_⟩♯ (maximum-reading x) hx)

    maximum-postfixed : ⟨ Postfixed maximum ⟩♯
    maximum-postfixed x hx = recΩ (operation maximum x)
      (λ { (a , ha , hxa) → monotone a maximum (contains-candidate a ha) x
        (snd (subst ⟨_⟩♯ (candidate-reading a) ha) x hxa) })
      (subst ⟨_⟩♯ (maximum-reading x) hx)

    greatest : (a : S) → ⟨ a ⊆ˢ carrier ⟩♯ → ⟨ Postfixed a ⟩♯
      → ⟨ a ⊆ˢ maximum ⟩♯
    greatest a ha hp = contains-candidate a
      (subst ⟨_⟩♯ (sym (candidate-reading a)) (ha , hp))

    step : S
    step = ℩ (separate carrier (stepFormula maximum))

    step-reading : (x : S)
      → (x ∈ˢ step) ≡ ((x ∈ˢ carrier) ∧̃ operation maximum x)
    step-reading x = ℩-spec (separate carrier (stepFormula maximum)) x
      ∙ cong ((x ∈ˢ carrier) ∧̃_) (stepReading maximum x)

    maximum-subset-step : ⟨ maximum ⊆ˢ step ⟩♯
    maximum-subset-step x hx = subst ⟨_⟩♯ (sym (step-reading x))
      (maximum-bounded x hx , maximum-postfixed x hx)

    step-bounded : ⟨ step ⊆ˢ carrier ⟩♯
    step-bounded x hx = fst (subst ⟨_⟩♯ (step-reading x) hx)

    step-postfixed : ⟨ Postfixed step ⟩♯
    step-postfixed x hx = monotone maximum step maximum-subset-step x
      (snd (subst ⟨_⟩♯ (step-reading x) hx))

    step-subset-maximum : ⟨ step ⊆ˢ maximum ⟩♯
    step-subset-maximum = greatest step step-bounded step-postfixed

    fixed : (x : S) → (x ∈ˢ maximum) ≡ operation maximum x
    fixed x = Ω♯⁺≡ (maximum-postfixed x) (λ hx → step-subset-maximum x
      (subst ⟨_⟩♯ (sym (step-reading x)) (bounded maximum x hx , hx)))
