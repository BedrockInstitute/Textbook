{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.AtomicClosure {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( unary; unary-reading )
open import Forcing.AtomicSyntax 𝒮
  using ( Rel; Match; Bisim; Step; EqForce; MemForce; postAt; stepAt; eqForceAt; memForceAt
        ; step-monotone; eqForce-reading; memForce-reading; post-reading; step-reading )
import K10.DefinableFixedPoint
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

private
  i₁ : ∀ {n} → Fin (suc (suc n))
  i₁ = suc zero

  i₂ : ∀ {n} → Fin (suc (suc (suc n)))
  i₂ = suc i₁

  i₃ : ∀ {n} → Fin (suc (suc (suc (suc n))))
  i₃ = suc i₂

  i₄ : ∀ {n} → Fin (suc (suc (suc (suc (suc n)))))
  i₄ = suc i₃

  i₅ : ∀ {n} → Fin (suc (suc (suc (suc (suc (suc n))))))
  i₅ = suc i₄

eqForceFormula : (B R z s t : S) → Formula S 1
eqForceFormula B R z s t = unary (eqForceAt i₅ i₄ i₃ zero i₂ i₁)
  (t ∷ s ∷ z ∷ R ∷ B ∷ [])

eqForceFormula-reading : (B R z s t p : S)
  → ((p ∷ []) ⊨ eqForceFormula B R z s t) ≡ EqForce B R z p s t
eqForceFormula-reading B R z s t p = unary-reading (eqForceAt i₅ i₄ i₃ zero i₂ i₁)
  (t ∷ s ∷ z ∷ R ∷ B ∷ []) p ∙ eqForce-reading i₅ i₄ i₃ zero i₂ i₁ (p ∷ t ∷ s ∷ z ∷ R ∷ B ∷ [])

memForceFormula : (B R z s t : S) → Formula S 1
memForceFormula B R z s t = unary (memForceAt i₅ i₄ i₃ zero i₂ i₁)
  (t ∷ s ∷ z ∷ R ∷ B ∷ [])

memForceFormula-reading : (B R z s t p : S)
  → ((p ∷ []) ⊨ memForceFormula B R z s t) ≡ MemForce B R z p s t
memForceFormula-reading B R z s t p = unary-reading (memForceAt i₅ i₄ i₃ zero i₂ i₁)
  (t ∷ s ∷ z ∷ R ∷ B ∷ []) p ∙ memForce-reading i₅ i₄ i₃ zero i₂ i₁ (p ∷ t ∷ s ∷ z ∷ R ∷ B ∷ [])

module WithSeparation
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))) where

  equalityConditions : (B R z s t : S) → S
  equalityConditions B R z s t = ℩ (separate B (eqForceFormula B R z s t))

  equalityConditions-reading : (B R z s t p : S)
    → (p ∈ˢ equalityConditions B R z s t) ≡ EqForce B R z p s t
  equalityConditions-reading B R z s t p =
    ℩-spec (separate B (eqForceFormula B R z s t)) p
    ∙ cong ((p ∈ˢ B) ∧̃_) (eqForceFormula-reading B R z s t p)
    ∙ Ω♯≡ snd (λ h → fst h , h)

  equalityConditions-bounded : (B R z s t : S) → ⟨ equalityConditions B R z s t ⊆ˢ B ⟩♯
  equalityConditions-bounded B R z s t p h = fst
    (subst ⟨_⟩♯ (equalityConditions-reading B R z s t p) h)

  membershipConditions : (B R z s t : S) → S
  membershipConditions B R z s t = ℩ (separate B (memForceFormula B R z s t))

  membershipConditions-reading : (B R z s t p : S)
    → (p ∈ˢ membershipConditions B R z s t) ≡ MemForce B R z p s t
  membershipConditions-reading B R z s t p =
    ℩-spec (separate B (memForceFormula B R z s t)) p
    ∙ cong ((p ∈ˢ B) ∧̃_) (memForceFormula-reading B R z s t p)
    ∙ Ω♯≡ snd (λ h → fst h , h)

  membershipConditions-bounded : (B R z s t : S) → ⟨ membershipConditions B R z s t ⊆ˢ B ⟩♯
  membershipConditions-bounded B R z s t p h = fst
    (subst ⟨_⟩♯ (membershipConditions-reading B R z s t p) h)

module WithOperations
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  module Operations = K10.DefinableFixedPoint.WithOperations 𝒮 separate unite power
  open WithSeparation separate public

  module Bounded (B R z X : S) where

    postFormula : Formula S 1
    postFormula = unary (postAt i₄ i₃ i₂ i₁ zero) (X ∷ z ∷ R ∷ B ∷ [])

    postFormula-reading : (F : S)
      → ((F ∷ []) ⊨ postFormula) ≡ (∀̃[ q ∶ S ] (q ∈ˢ F) ⇒̃ Step B R z X F q)
    postFormula-reading F = unary-reading (postAt i₄ i₃ i₂ i₁ zero)
      (X ∷ z ∷ R ∷ B ∷ []) F ∙ post-reading i₄ i₃ i₂ i₁ zero (F ∷ X ∷ z ∷ R ∷ B ∷ [])

    stepFormula : S → Formula S 1
    stepFormula F = unary (stepAt i₅ i₄ i₃ i₂ i₁ zero) (F ∷ X ∷ z ∷ R ∷ B ∷ [])

    stepFormula-reading : (F q : S)
      → ((q ∷ []) ⊨ stepFormula F) ≡ Step B R z X F q
    stepFormula-reading F q = unary-reading (stepAt i₅ i₄ i₃ i₂ i₁ zero)
      (F ∷ X ∷ z ∷ R ∷ B ∷ []) q ∙ step-reading i₅ i₄ i₃ i₂ i₁ zero (q ∷ F ∷ X ∷ z ∷ R ∷ B ∷ [])

    module FixedPoint = Operations.For X (Step B R z X)
      postFormula postFormula-reading stepFormula stepFormula-reading
      (step-monotone B R z X) (λ F q → fst)

    open FixedPoint public
      using ( maximum; maximum-bounded; maximum-postfixed; fixed )

    maximum-bisim : ⟨ Bisim B R z maximum ⟩♯
    maximum-bisim p s t = rec¬¬
      (Match false B R z maximum p s t ∧̃ Match true B R z maximum p t s)
      (λ { (q , htr , hq) →
      snd (maximum-postfixed q hq) p s t htr })

    greatest-bisim : (F : S) → ⟨ F ⊆ˢ X ⟩♯ → ⟨ Bisim B R z F ⟩♯
      → ⟨ F ⊆ˢ maximum ⟩♯
    greatest-bisim F sub h = FixedPoint.greatest F sub
      (λ q hq → sub q hq , λ p s t htr → h p s t ∣ q , htr , hq ∣¬¬)
