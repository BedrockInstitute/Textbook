{-# OPTIONS --cubical --safe --guardedness #-}

module Forcing.FiniteSyntax where

open import Base.Prelude
open import FOL.Syntax
  using ( Formula; Term; con; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Manipulation.ConstantMapping using ( mapTm; mapFo )

module Along {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B)
  (cover : (b : B) → ∥ Σ[ a ∶ A ] f a ≡ b ∥₁) where

  lift-term : ∀ {n} (t : Term B n) → ∥ Σ[ s ∶ Term A n ] mapTm f s ≡ t ∥₁
  lift-term (con b) = map₁ (λ { (a , equal) → con a , cong con equal }) (cover b)
  lift-term (var i) = ∣ var i , refl ∣₁

  lift-formula : ∀ {n} (φ : Formula B n) → ∥ Σ[ ψ ∶ Formula A n ] mapFo f ψ ≡ φ ∥₁
  lift-formula (t ∈̇ u) = rec₁ squash₁
    (λ { (s , left) → map₁ (λ { (v , right) → s ∈̇ v , cong₂ _∈̇_ left right })
      (lift-term u) }) (lift-term t)
  lift-formula (t ≐ u) = rec₁ squash₁
    (λ { (s , left) → map₁ (λ { (v , right) → s ≐ v , cong₂ _≐_ left right })
      (lift-term u) }) (lift-term t)
  lift-formula (φ ∧̇ ψ) = rec₁ squash₁
    (λ { (χ , left) → map₁ (λ { (θ , right) → χ ∧̇ θ , cong₂ _∧̇_ left right })
      (lift-formula ψ) }) (lift-formula φ)
  lift-formula (φ ∨̇ ψ) = rec₁ squash₁
    (λ { (χ , left) → map₁ (λ { (θ , right) → χ ∨̇ θ , cong₂ _∨̇_ left right })
      (lift-formula ψ) }) (lift-formula φ)
  lift-formula (φ ⇒̇ ψ) = rec₁ squash₁
    (λ { (χ , left) → map₁ (λ { (θ , right) → χ ⇒̇ θ , cong₂ _⇒̇_ left right })
      (lift-formula ψ) }) (lift-formula φ)
  lift-formula ⊥̇ = ∣ ⊥̇ , refl ∣₁
  lift-formula (∃̇ φ) = map₁ (λ { (ψ , equal) → ∃̇ ψ , cong ∃̇_ equal }) (lift-formula φ)
  lift-formula (∀̇ φ) = map₁ (λ { (ψ , equal) → ∀̇ ψ , cong ∀̇_ equal }) (lift-formula φ)
  lift-formula (∀̇∈ t φ) = rec₁ squash₁
    (λ { (s , bound) → map₁ (λ { (ψ , body) → ∀̇∈ s ψ , cong₂ ∀̇∈ bound body })
      (lift-formula φ) }) (lift-term t)
  lift-formula (∃̇∈ t φ) = rec₁ squash₁
    (λ { (s , bound) → map₁ (λ { (ψ , body) → ∃̇∈ s ψ , cong₂ ∃̇∈ bound body })
      (lift-formula φ) }) (lift-term t)
