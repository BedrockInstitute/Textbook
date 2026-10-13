{-# OPTIONS --cubical --safe --guardedness #-}

module Forcing.FiniteSyntax where

open import Base.Prelude
open import FOL.Syntax
  using ( Formula; Term; con; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Manipulation.ConstantMapping using ( mapTm; mapFo )
open import Base.DoubleNegationSheaf using ( ∥_∥♯[_] )
open import Forcing.Stable using ( ∣_∣¬¬; map¬¬; bind¬¬ )

module Along {ℓ ℓ' ℓ₀} {A : Type ℓ} {B : Type ℓ'} (f : A → B)
  (cover : (b : B) → ∥ Σ[ a ∶ A ] f a ≡ b ∥♯[ ℓ₀ ]) where

  lift-term : ∀ {n} (t : Term B n) → ∥ Σ[ s ∶ Term A n ] mapTm f s ≡ t ∥♯[ ℓ₀ ]
  lift-term (con b) = map¬¬ (λ { (a , equal) → con a , cong con equal }) (cover b)
  lift-term (var i) = ∣ var i , refl ∣¬¬

  lift-formula : ∀ {n} (φ : Formula B n) → ∥ Σ[ ψ ∶ Formula A n ] mapFo f ψ ≡ φ ∥♯[ ℓ₀ ]
  lift-formula (t ∈̇ u) = bind¬¬ (lift-term t)
    (λ { (s , left) → map¬¬ (λ { (v , right) → s ∈̇ v , cong₂ _∈̇_ left right })
      (lift-term u) })
  lift-formula (t ≐ u) = bind¬¬ (lift-term t)
    (λ { (s , left) → map¬¬ (λ { (v , right) → s ≐ v , cong₂ _≐_ left right })
      (lift-term u) })
  lift-formula (φ ∧̇ ψ) = bind¬¬ (lift-formula φ)
    (λ { (χ , left) → map¬¬ (λ { (θ , right) → χ ∧̇ θ , cong₂ _∧̇_ left right })
      (lift-formula ψ) })
  lift-formula (φ ∨̇ ψ) = bind¬¬ (lift-formula φ)
    (λ { (χ , left) → map¬¬ (λ { (θ , right) → χ ∨̇ θ , cong₂ _∨̇_ left right })
      (lift-formula ψ) })
  lift-formula (φ ⇒̇ ψ) = bind¬¬ (lift-formula φ)
    (λ { (χ , left) → map¬¬ (λ { (θ , right) → χ ⇒̇ θ , cong₂ _⇒̇_ left right })
      (lift-formula ψ) })
  lift-formula ⊥̇ = ∣ ⊥̇ , refl ∣¬¬
  lift-formula (∃̇ φ) = map¬¬ (λ { (ψ , equal) → ∃̇ ψ , cong ∃̇_ equal }) (lift-formula φ)
  lift-formula (∀̇ φ) = map¬¬ (λ { (ψ , equal) → ∀̇ ψ , cong ∀̇_ equal }) (lift-formula φ)
  lift-formula (∀̇∈ t φ) = bind¬¬ (lift-term t)
    (λ { (s , bound) → map¬¬ (λ { (ψ , body) → ∀̇∈ s ψ , cong₂ ∀̇∈ bound body })
      (lift-formula φ) })
  lift-formula (∃̇∈ t φ) = bind¬¬ (lift-term t)
    (λ { (s , bound) → map¬¬ (λ { (ψ , body) → ∃̇∈ s ψ , cong₂ ∃̇∈ bound body })
      (lift-formula φ) })
