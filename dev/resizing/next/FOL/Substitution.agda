{-# OPTIONS --cubical --safe --guardedness #-}
module FOL.Substitution where

open import Base.Prelude

open import FOL.Syntax
  using ( Term; con; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )

private variable
  ℓK : Level
  n m k : ℕ

module _ {K : Type ℓK} where

  Subst : ℕ → ℕ → Type ℓK
  Subst n m = Fin n → Term K m

  infixl 20 _⟨_⟩ₜ
  _⟨_⟩ₜ : Term K n → Subst n m → Term K m
  con c ⟨ σ ⟩ₜ = con c
  var i ⟨ σ ⟩ₜ = σ i

  ids : Subst n n
  ids = var

  infixl 7 _⨾_
  _⨾_ : Subst n m → Subst m k → Subst n k
  (σ ⨾ τ) i = σ i ⟨ τ ⟩ₜ

  wkₜ : Term K n → Term K (suc n)
  wkₜ (con c) = con c
  wkₜ (var i) = var (suc i)

  wk : Subst n (suc n)
  wk i = var (suc i)

  ⇑ : Subst n m → Subst (suc n) (suc m)
  ⇑ σ zero = var zero
  ⇑ σ (suc i) = wkₜ (σ i)

  pair : Term K n → Term K n → Subst 2 n
  pair t u zero = t
  pair t u (suc zero) = u

  wk-lift : (t : Term K n) (σ : Subst n m) → wkₜ t ⟨ ⇑ σ ⟩ₜ ≡ wkₜ (t ⟨ σ ⟩ₜ)
  wk-lift (con c) σ = refl
  wk-lift (var i) σ = refl

  pair-⨾ : (t u : Term K n) (σ : Subst n m) → pair t u ⨾ σ ≡ pair (t ⟨ σ ⟩ₜ) (u ⟨ σ ⟩ₜ)
  pair-⨾ t u σ = funExt λ { zero → refl ; (suc zero) → refl }

  infixl 20 _⟪_⟫
  _⟪_⟫ : Formula K n → Subst n m → Formula K m
  (t ∈̇ u) ⟪ σ ⟫ = (t ⟨ σ ⟩ₜ) ∈̇ (u ⟨ σ ⟩ₜ)
  (t ≐ u) ⟪ σ ⟫ = (t ⟨ σ ⟩ₜ) ≐ (u ⟨ σ ⟩ₜ)
  (φ ∧̇ ψ) ⟪ σ ⟫ = φ ⟪ σ ⟫ ∧̇ ψ ⟪ σ ⟫
  (φ ∨̇ ψ) ⟪ σ ⟫ = φ ⟪ σ ⟫ ∨̇ ψ ⟪ σ ⟫
  (φ ⇒̇ ψ) ⟪ σ ⟫ = φ ⟪ σ ⟫ ⇒̇ ψ ⟪ σ ⟫
  ⊥̇ ⟪ σ ⟫ = ⊥̇
  (∃̇ φ) ⟪ σ ⟫ = ∃̇ (φ ⟪ ⇑ σ ⟫)
  (∀̇ φ) ⟪ σ ⟫ = ∀̇ (φ ⟪ ⇑ σ ⟫)
  (∀̇∈ t φ) ⟪ σ ⟫ = ∀̇∈ (t ⟨ σ ⟩ₜ) (φ ⟪ ⇑ σ ⟫)
  (∃̇∈ t φ) ⟪ σ ⟫ = ∃̇∈ (t ⟨ σ ⟩ₜ) (φ ⟪ ⇑ σ ⟫)
