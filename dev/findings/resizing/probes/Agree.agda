{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-12): under NullResizing the stable reading (StableTruth) and the
-- book's sheaf reading (sheafTruth) assign logically equivalent truth values to
-- every formula in every environment.  Without NullResizing they differ exactly at
-- the unbounded ∃ and at ∨ (sheaf existential at ℓ versus double negation at ℓ+1).
open import Base.Prelude
module Agree {ℓ : Level} where

open import Base.DoubleNegationSheaf
  using ( ∥_∥♯[_]; ∥_∥♯ₚ[_]; ∣_∣♯; null∥∥♯; ∥∥♯→¬¬; ⟨_⟩♯ )
open import Base.InternalClassical using ( null→stableˢ )
open import Base.Resizing using ( NullResizing )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; Term; con; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
import FOL.Semantics
open import V.Hierarchy {ℓ} using ( V♯; 𝒮̃ᵥ )
open import StableTruth {ℓ} using ( 𝒮⁺; stableTruth )

open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

private
  module SemSh = FOL.Semantics 𝒮̃ᵥ (sheafTruth V♯)
  module SemSt = FOL.Semantics 𝒮⁺ stableTruth
  module Sh = SemSh.At V♯ id
  module St = SemSt.At V♯ id

-- the two term evaluations agree definitionally on each constructor
ev : ∀ {n} (t : Term V♯ n) (γ : Vec V♯ n) → St.⟦ t ⟧ γ ≡ Sh.⟦ t ⟧ γ
ev (con k) γ = refl
ev (var i) γ = refl

module _ (nr : NullResizing ℓ) where

  -- the one step that costs the atom: a double negation at ℓ+1 enters the sheaf existential at ℓ
  ¬¬→♯ : (X : Type (ℓ-suc ℓ)) → ((X → ⊥₀) → ⊥₀) → ∥ X ∥♯[ ℓ ]
  ¬¬→♯ X nn = null→stableˢ ∥ X ∥♯ₚ[ ℓ ] (nr ∥ X ∥♯ₚ[ ℓ ] (null∥∥♯ X)) (null∥∥♯ X) λ k → nn λ x → k ∣ x ∣♯

  ♯→¬¬ : (X : Type (ℓ-suc ℓ)) → ∥ X ∥♯[ ℓ ] → ((X → ⊥₀) → ⊥₀)
  ♯→¬¬ X t k = ∥∥♯→¬¬ t (rec₁ isProp⊥ k)

  agree : ∀ {n} (φ : Formula V♯ n) (γ : Vec V♯ n)
        → (⟨ γ St.⊨ φ ⟩♯ → ⟨ γ Sh.⊨ φ ⟩♯) × (⟨ γ Sh.⊨ φ ⟩♯ → ⟨ γ St.⊨ φ ⟩♯)
  agree (t ∈̇ u) γ = subst2 _∈ᵗ_ (ev t γ) (ev u γ) , subst2 _∈ᵗ_ (sym (ev t γ)) (sym (ev u γ))
  agree (t ≐ u) γ = subst2 _≡_ (ev t γ) (ev u γ) , subst2 _≡_ (sym (ev t γ)) (sym (ev u γ))
  agree (φ ∧̇ ψ) γ = (λ p → agree φ γ .fst (p .fst) , agree ψ γ .fst (p .snd))
                  , (λ p → agree φ γ .snd (p .fst) , agree ψ γ .snd (p .snd))
  agree (φ ∨̇ ψ) γ =
      (λ nn → ¬¬→♯ _ λ k → nn (rec₁ isProp⊥ λ s → k (⊎-rec (λ a → inl (agree φ γ .fst a)) (λ b → inr (agree ψ γ .fst b)) s)))
    , (λ t k → ♯→¬¬ _ t λ s → k ∣ ⊎-rec (λ a → inl (agree φ γ .snd a)) (λ b → inr (agree ψ γ .snd b)) s ∣₁)
  agree (φ ⇒̇ ψ) γ = (λ f a → agree ψ γ .fst (f (agree φ γ .snd a)))
                  , (λ f a → agree ψ γ .snd (f (agree φ γ .fst a)))
  agree ⊥̇ γ = (λ b → b) , (λ b → b)
  agree (∃̇ φ) γ =
      (λ nn → ¬¬→♯ _ λ k → nn (rec₁ isProp⊥ λ u → k (u .fst , agree φ (u .fst ∷ γ) .fst (u .snd))))
    , (λ t k → ♯→¬¬ _ t λ u → k ∣ u .fst , agree φ (u .fst ∷ γ) .snd (u .snd) ∣₁)
  agree (∀̇ φ) γ = (λ h x → agree φ (x ∷ γ) .fst (h x)) , (λ h x → agree φ (x ∷ γ) .snd (h x))
  agree (∀̇∈ t φ) γ =
      (λ h x m → agree φ (x ∷ γ) .fst (h x (subst (x ∈ᵗ_) (sym (ev t γ)) m)))
    , (λ h x m → agree φ (x ∷ γ) .snd (h x (subst (x ∈ᵗ_) (ev t γ) m)))
  agree (∃̇∈ t φ) γ =
      (λ nn → ¬¬→♯ _ λ k → nn (rec₁ isProp⊥ λ u →
          k (u .fst , subst (u .fst ∈ᵗ_) (ev t γ) (u .snd .fst) , agree φ (u .fst ∷ γ) .fst (u .snd .snd))))
    , (λ t' k → ♯→¬¬ _ t' λ u →
          k ∣ u .fst , subst (u .fst ∈ᵗ_) (sym (ev t γ)) (u .snd .fst) , agree φ (u .fst ∷ γ) .snd (u .snd .snd) ∣₁)
