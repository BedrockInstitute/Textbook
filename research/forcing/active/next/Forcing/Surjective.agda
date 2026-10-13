{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯; ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Hyperdoctrine using ( Hyperdoctrine; Morphism )
open import FOL.ZFStructure using ( ZFStructure; stableTruth; stableUniform; module Pullback )
open import Forcing.Stable using ( ¬¬♯; rec¬¬; map¬¬; bind¬¬ )
open ZFStructure using ( S )

module Forcing.Surjective {ℓ ℓK : Level} {K : Type ℓK} (𝒮₁ 𝒮₂ : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ)))
  (ι₁ : K → S 𝒮₁) (ι₂ : K → S 𝒮₂) where

open Pullback 𝒮₁ 𝒮₂ (stableTruth (S 𝒮₁)) (stableTruth (S 𝒮₂)) (stableUniform (S 𝒮₁) (S 𝒮₂)) ι₁ ι₂ public
  using ( module Sem₁; module Sem₂ )
open ZFStructure 𝒮₁ using () renaming ( _∈ˢ_ to _∈₁_ ; _≈ˢ_ to _≈₁_ )
open ZFStructure 𝒮₂ using () renaming ( _∈ˢ_ to _∈₂_ ; _≈ˢ_ to _≈₂_ )
private module H₁ = Hyperdoctrine Sem₁.hyperdoctrine using ( ∃[_]; ∀[_]; ⟦_⟧ )
private module H₂ = Hyperdoctrine Sem₂.hyperdoctrine using ( ∃[_]; ∀[_]; ⟦_⟧; bound; _⇒_; _∧_ )

record StrongHom : Type (ℓ-max (ℓ-suc (ℓ-suc ℓ)) ℓK) where
  field
    g      : S 𝒮₁ → S 𝒮₂
    g-con  : (c : K) → g (ι₁ c) ≡ ι₂ c
    g-∈    : (x y : S 𝒮₁) → g x ∈₂ g y ≡ x ∈₁ y
    g-≈    : (x y : S 𝒮₁) → g x ≈₂ g y ≡ x ≈₁ y
    g-onto : (y : S 𝒮₂) → ⟨ ¬¬♯ (Σ[ x ∶ S 𝒮₁ ] (g x ≡ y)) ⟩♯

module Onto (h : StrongHom) where
  open StrongHom h
  open Pullback.Along 𝒮₁ 𝒮₂ (stableTruth (S 𝒮₁)) (stableTruth (S 𝒮₂)) (stableUniform (S 𝒮₁) (S 𝒮₂)) ι₁ ι₂
    g g-con g-∈ g-≈ public using ( morphism )
  open Morphism morphism public using ( act; Obligation; preserve )

  private
    cons-g : {n : ℕ} (x : S 𝒮₁) (ρ : Sem₁.Env n)
           → (λ i → g (Sem₁.cons x ρ i)) ≡ Sem₂.cons (g x) (λ i → g (ρ i))
    cons-g x ρ = funExt λ { zero → refl ; (suc i) → refl }

  ∃-commutes : {n : ℕ} (a : Sem₂.Predicate (suc n)) → act (H₂.∃[ a ]) ≡ H₁.∃[ act a ]
  ∃-commutes {n} a = funExt λ ρ → Ω♯≡ (fwd ρ) (bwd ρ)
    where
    fwd : (ρ : Sem₁.Env n) → ⟨ act (H₂.∃[ a ]) ρ ⟩♯ → ⟨ H₁.∃[ act a ] ρ ⟩♯
    fwd ρ h = bind¬¬ h λ w → map¬¬ (λ v → v .fst
      , subst (λ r → ⟨ a r ⟩♯)
          (cong (λ z → Sem₂.cons z (λ i → g (ρ i))) (sym (v .snd)) ∙ sym (cons-g (v .fst) ρ))
          (w .snd)) (g-onto (w .fst))
    bwd : (ρ : Sem₁.Env n) → ⟨ H₁.∃[ act a ] ρ ⟩♯ → ⟨ act (H₂.∃[ a ]) ρ ⟩♯
    bwd ρ = map¬¬ λ w → g (w .fst) , subst (λ r → ⟨ a r ⟩♯) (cons-g (w .fst) ρ) (w .snd)

  ∀-commutes : {n : ℕ} (a : Sem₂.Predicate (suc n)) → act (H₂.∀[ a ]) ≡ H₁.∀[ act a ]
  ∀-commutes {n} a = funExt λ ρ → Ω♯≡ (fwd ρ) (bwd ρ)
    where
    fwd : (ρ : Sem₁.Env n) → ⟨ act (H₂.∀[ a ]) ρ ⟩♯ → ⟨ H₁.∀[ act a ] ρ ⟩♯
    fwd ρ h x = subst (λ r → ⟨ a r ⟩♯) (sym (cons-g x ρ)) (h (g x))
    bwd : (ρ : Sem₁.Env n) → ⟨ H₁.∀[ act a ] ρ ⟩♯ → ⟨ act (H₂.∀[ a ]) ρ ⟩♯
    bwd ρ h y = rec¬¬ (a (Sem₂.cons y (λ i → g (ρ i))))
      (λ v → subst (λ r → ⟨ a r ⟩♯)
        (cons-g (v .fst) ρ ∙ cong (λ z → Sem₂.cons z (λ i → g (ρ i))) (v .snd)) (h (v .fst)))
      (g-onto y)

  surjective-obligation : {n : ℕ} (φ : Formula K n) → Obligation φ
  surjective-obligation (t ∈̇ u) = tt*
  surjective-obligation (t ≐ u) = tt*
  surjective-obligation (φ ∧̇ ψ) = surjective-obligation φ , surjective-obligation ψ
  surjective-obligation (φ ∨̇ ψ) = surjective-obligation φ , surjective-obligation ψ
  surjective-obligation (φ ⇒̇ ψ) = surjective-obligation φ , surjective-obligation ψ
  surjective-obligation ⊥̇ = tt*
  surjective-obligation (∃̇ φ) = surjective-obligation φ , ∃-commutes H₂.⟦ φ ⟧
  surjective-obligation (∀̇ φ) = surjective-obligation φ , ∀-commutes H₂.⟦ φ ⟧
  surjective-obligation (∀̇∈ t φ) = surjective-obligation φ , ∀-commutes (H₂.bound t H₂.⇒ H₂.⟦ φ ⟧)
  surjective-obligation (∃̇∈ t φ) = surjective-obligation φ , ∃-commutes (H₂.bound t H₂.∧ H₂.⟦ φ ⟧)

  elementary : {n : ℕ} (φ : Formula K n) → act H₂.⟦ φ ⟧ ≡ H₁.⟦ φ ⟧
  elementary φ = preserve φ (surjective-obligation φ)
