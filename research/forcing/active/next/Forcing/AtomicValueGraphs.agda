{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.AtomicValueGraphs {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; Term; var; con; _∈̇_; _∧̇_; _⇒̇_; ∀̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf )
open import Forcing.Coding 𝒮 using ( instantiate; instantiate-reading; Fits )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce; MemForce; eqForceAt; memForceAt )
import Forcing.AtomicClosure
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

EqualityValue : S → S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
EqualityValue B R z E s t = ∀̃[ p ∶ S ]
  ((p ∈ˢ E) ⇒̃ EqForce B R z p s t) ∧̃ (EqForce B R z p s t ⇒̃ (p ∈ˢ E))

MembershipValue : S → S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
MembershipValue B R z E s t = ∀̃[ p ∶ S ]
  ((p ∈ˢ E) ⇒̃ MemForce B R z p s t) ∧̃ (MemForce B R z p s t ⇒̃ (p ∈ˢ E))

equalityValueAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
equalityValueAt B R z E s t = ∀̇
  (((var zero ∈̇ var (suc E)) ⇒̇ eqForceAt (suc B) (suc R) (suc z) zero (suc s) (suc t))
  ∧̇ (eqForceAt (suc B) (suc R) (suc z) zero (suc s) (suc t) ⇒̇ (var zero ∈̇ var (suc E))))

membershipValueAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
membershipValueAt B R z E s t = ∀̇
  (((var zero ∈̇ var (suc E)) ⇒̇ memForceAt (suc B) (suc R) (suc z) zero (suc s) (suc t))
  ∧̇ (memForceAt (suc B) (suc R) (suc z) zero (suc s) (suc t) ⇒̇ (var zero ∈̇ var (suc E))))

equalityValue-reading : ∀ {n} (B R z E s t : Fin n) (γ : Vec S n)
  → (γ ⊨ equalityValueAt B R z E s t)
    ≡ EqualityValue (lookup B γ) (lookup R γ) (lookup z γ)
      (lookup E γ) (lookup s γ) (lookup t γ)
equalityValue-reading B R z E s t γ = Ω♯≡ (λ h → h) (λ h → h)

membershipValue-reading : ∀ {n} (B R z E s t : Fin n) (γ : Vec S n)
  → (γ ⊨ membershipValueAt B R z E s t)
    ≡ MembershipValue (lookup B γ) (lookup R γ) (lookup z γ)
      (lookup E γ) (lookup s γ) (lookup t γ)
membershipValue-reading B R z E s t γ = Ω♯≡ (λ h → h) (λ h → h)

private
  i₀ i₁ i₂ i₃ i₄ i₅ : Fin 6
  i₀ = zero
  i₁ = suc zero
  i₂ = suc (suc zero)
  i₃ = suc (suc (suc zero))
  i₄ = suc (suc (suc (suc zero)))
  i₅ = suc (suc (suc (suc (suc zero))))

  parameters : (B R z : S) → Fin 6 → Term S 3
  parameters B R z zero = var zero
  parameters B R z (suc zero) = var (suc zero)
  parameters B R z (suc (suc zero)) = var (suc (suc zero))
  parameters B R z (suc (suc (suc zero))) = con z
  parameters B R z (suc (suc (suc (suc zero)))) = con R
  parameters B R z (suc (suc (suc (suc (suc zero))))) = con B

  parameters-fits : (B R z E s t : S)
    → Fits (parameters B R z) (E ∷ s ∷ t ∷ []) (E ∷ s ∷ t ∷ z ∷ R ∷ B ∷ [])
  parameters-fits B R z E s t zero = refl
  parameters-fits B R z E s t (suc zero) = refl
  parameters-fits B R z E s t (suc (suc zero)) = refl
  parameters-fits B R z E s t (suc (suc (suc zero))) = refl
  parameters-fits B R z E s t (suc (suc (suc (suc zero)))) = refl
  parameters-fits B R z E s t (suc (suc (suc (suc (suc zero))))) = refl

equalityGraph : (B R z : S) → Formula S 3
equalityGraph B R z = instantiate (parameters B R z) (equalityValueAt i₅ i₄ i₃ i₀ i₁ i₂)

membershipGraph : (B R z : S) → Formula S 3
membershipGraph B R z = instantiate (parameters B R z) (membershipValueAt i₅ i₄ i₃ i₀ i₁ i₂)

equalityGraph-reading : (B R z E s t : S)
  → ((E ∷ s ∷ t ∷ []) ⊨ equalityGraph B R z) ≡ EqualityValue B R z E s t
equalityGraph-reading B R z E s t = Ω♯≡ (λ h → h) (λ h → h)

membershipGraph-reading : (B R z E s t : S)
  → ((E ∷ s ∷ t ∷ []) ⊨ membershipGraph B R z) ≡ MembershipValue B R z E s t
membershipGraph-reading B R z E s t = Ω♯≡ (λ h → h) (λ h → h)

module WithSeparation
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))) where

  module Conditions = Forcing.AtomicClosure.WithSeparation 𝒮 separate
  open Conditions public
    using ( equalityConditions; equalityConditions-reading; equalityConditions-bounded
          ; membershipConditions; membershipConditions-reading; membershipConditions-bounded )

  equalityGraph-total : (B R z s t : S)
    → ⟨ (equalityConditions B R z s t ∷ s ∷ t ∷ []) ⊨ equalityGraph B R z ⟩♯
  equalityGraph-total B R z s t = subst ⟨_⟩♯
    (sym (equalityGraph-reading B R z (equalityConditions B R z s t) s t))
    (λ p → (λ h → subst ⟨_⟩♯ (equalityConditions-reading B R z s t p) h) ,
      (λ h → subst ⟨_⟩♯ (sym (equalityConditions-reading B R z s t p)) h))

  membershipGraph-total : (B R z s t : S)
    → ⟨ (membershipConditions B R z s t ∷ s ∷ t ∷ []) ⊨ membershipGraph B R z ⟩♯
  membershipGraph-total B R z s t = subst ⟨_⟩♯
    (sym (membershipGraph-reading B R z (membershipConditions B R z s t) s t))
    (λ p → (λ h → subst ⟨_⟩♯ (membershipConditions-reading B R z s t p) h) ,
      (λ h → subst ⟨_⟩♯ (sym (membershipConditions-reading B R z s t p)) h))

  equalityGraph-only : (B R z E s t : S)
    → ⟨ (E ∷ s ∷ t ∷ []) ⊨ equalityGraph B R z ⟩♯ → E ≡ equalityConditions B R z s t
  equalityGraph-only B R z E s t h = extensional (λ p →
    let hp = subst ⟨_⟩♯ (equalityGraph-reading B R z E s t) h p
    in Ω♯≡ (fst hp) (snd hp) ∙ sym (equalityConditions-reading B R z s t p))

  membershipGraph-only : (B R z E s t : S)
    → ⟨ (E ∷ s ∷ t ∷ []) ⊨ membershipGraph B R z ⟩♯ → E ≡ membershipConditions B R z s t
  membershipGraph-only B R z E s t h = extensional (λ p →
    let hp = subst ⟨_⟩♯ (membershipGraph-reading B R z E s t) h p
    in Ω♯≡ (fst hp) (snd hp) ∙ sym (membershipConditions-reading B R z s t p))

  equalityGraph-unique : (B R z s t : S)
    → isContr (Σ[ E ∶ S ] ⟨ (E ∷ s ∷ t ∷ []) ⊨ equalityGraph B R z ⟩♯)
  equalityGraph-unique B R z s t =
    (equalityConditions B R z s t , equalityGraph-total B R z s t) ,
    λ { (E , h) → Σ≡Prop (λ E → snd (fst ((E ∷ s ∷ t ∷ []) ⊨ equalityGraph B R z)))
      (sym (equalityGraph-only B R z E s t h)) }

  membershipGraph-unique : (B R z s t : S)
    → isContr (Σ[ E ∶ S ] ⟨ (E ∷ s ∷ t ∷ []) ⊨ membershipGraph B R z ⟩♯)
  membershipGraph-unique B R z s t =
    (membershipConditions B R z s t , membershipGraph-total B R z s t) ,
    λ { (E , h) → Σ≡Prop (λ E → snd (fst ((E ∷ s ∷ t ∷ []) ⊨ membershipGraph B R z)))
      (sym (membershipGraph-only B R z E s t h)) }
