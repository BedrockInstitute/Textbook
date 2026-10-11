{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.FormulaInference {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∣_∣♯; recΩ; module Connectives )
open import Base.Resizing using ( NullResizing )
open import FOL.Syntax using ( Formula; _⇒̇_; _∨̇_; ∃̇_ )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.ClassicalSheaf using ( stable♯ )
import Forcing.ConditionOrder
import Forcing.FormulaCode

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}

module AtOrder (B R z : S) (order : ConditionOrder B R z) where

  private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; below-refl )

  module WithConstants {κ} (K : Type κ) (ι : K → S) where

    module Compiled = Forcing.FormulaCode.Parameters.WithConstants 𝒮 B R z K ι
    open Compiled using ( Forces; implication-reading; existential-reading; disjunction-reading )

    implication-intro : ∀ {n} (φ ψ : Formula K n) (γ : Vec S n) (p : S)
      → ((q : S) → ⟨ Below B R z q p ⟩♯ → ⟨ Forces φ γ q ⟩♯ → ⟨ Forces ψ γ q ⟩♯) → ⟨ Forces (φ ⇒̇ ψ) γ p ⟩♯
    implication-intro φ ψ γ p step = subst ⟨_⟩♯ (sym (implication-reading φ ψ γ p)) step

    implication-elim : ∀ {n} (φ ψ : Formula K n) (γ : Vec S n) (p : S) → ⟨ Positive B z p ⟩♯
      → ⟨ Forces (φ ⇒̇ ψ) γ p ⟩♯ → ⟨ Forces φ γ p ⟩♯ → ⟨ Forces ψ γ p ⟩♯
    implication-elim φ ψ γ p positive implication =
      subst ⟨_⟩♯ (implication-reading φ ψ γ p) implication p (Conditions.below-refl p (fst positive) (snd positive))

    Witnesses : ∀ {n} → Formula K (suc n) → Vec S n → S → Ω♯⁺ ℓ
    Witnesses φ γ p = ∃̃[ x ∶ S ] Name B x ∧̃ Forces φ (x ∷ γ) p

    existential-from-density : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) (p : S)
      → ⟨ Conditions.Dense (Witnesses φ γ) p ⟩♯ → ⟨ Forces (∃̇ φ) γ p ⟩♯
    existential-from-density φ γ p dense = subst ⟨_⟩♯ (sym (existential-reading φ γ p))
      λ q hq all → recΩ ⊥̃ (λ { (r , hr , witnesses) → recΩ ⊥̃
        (λ { (x , hx , body) → all x hx r hr body }) witnesses }) (dense q hq)

    existential-density : (nr : NullResizing ℓ) → ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) (p : S)
      → ⟨ Forces (∃̇ φ) γ p ⟩♯ → ⟨ Conditions.Dense (Witnesses φ γ) p ⟩♯
    existential-density nr φ γ p forced q hq = stable♯ nr (∃̃[ r ∶ S ] Below B R z r q ∧̃ Witnesses φ γ r)
      λ missing → ⊥*-rec (subst ⟨_⟩♯ (existential-reading φ γ p) forced q hq
        λ x hx r hr body → ⊥₀-rec (missing ∣ r , hr , ∣ x , hx , body ∣♯ ∣♯))

    disjunction-from-density : ∀ {n} (φ ψ : Formula K n) (γ : Vec S n) (p : S)
      → ⟨ Conditions.Dense (λ q → Forces φ γ q ∨̃ Forces ψ γ q) p ⟩♯ → ⟨ Forces (φ ∨̇ ψ) γ p ⟩♯
    disjunction-from-density φ ψ γ p dense = subst ⟨_⟩♯ (sym (disjunction-reading φ ψ γ p))
      λ q hq both → recΩ ⊥̃ (λ { (r , hr , choices) → recΩ ⊥̃
        (λ { (inl left) → fst both r hr left ; (inr right) → snd both r hr right }) choices }) (dense q hq)

    disjunction-density : (nr : NullResizing ℓ) → ∀ {n} (φ ψ : Formula K n) (γ : Vec S n) (p : S)
      → ⟨ Forces (φ ∨̇ ψ) γ p ⟩♯ → ⟨ Conditions.Dense (λ q → Forces φ γ q ∨̃ Forces ψ γ q) p ⟩♯
    disjunction-density nr φ ψ γ p forced q hq = stable♯ nr
      (∃̃[ r ∶ S ] Below B R z r q ∧̃ (Forces φ γ r ∨̃ Forces ψ γ r))
      λ missing → ⊥*-rec (subst ⟨_⟩♯ (disjunction-reading φ ψ γ p) forced q hq
        ((λ r hr left → ⊥₀-rec (missing ∣ r , hr , ∣ inl left ∣♯ ∣♯)) ,
          λ r hr right → ⊥₀-rec (missing ∣ r , hr , ∣ inr right ∣♯ ∣♯)))
