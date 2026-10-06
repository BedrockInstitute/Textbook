{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.FormulaInference {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; _⇒̇_; _∨̇_; ∃̇_ )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
import Forcing.ConditionOrder
import Forcing.FormulaForcingClauses
import Forcing.Logic

open hPropView 𝒮

module AtOrder (B R z : S) (order : ConditionOrder B R z) where

  private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; below-refl )
  private module Syntax = Forcing.FormulaForcingClauses.AtParameters 𝒮 B R z using ( module WithConstants )
  private module Logic = Forcing.Logic.AtOrder 𝒮 B R z order using ( Regular )

  module WithConstants {κ} (K : Type κ) (ι : K → S) where

    module Clauses = Syntax.WithConstants K ι using ( disjunction-reading; existential-reading; implication-reading; module Compiled; universal-reading; conjunction-reading; bounded-universal-reading; negative-reading; bounded-existential-reading )
    module Compiled = Clauses.Compiled
    open Compiled using ( Forces )

    implication-intro : ∀ {n} (φ ψ : Formula K n) (γ : Vec S n) (p : S)
      → ((q : S) → ⟨ Below B R z q p ⟩ → ⟨ Forces φ γ q ⟩ → ⟨ Forces ψ γ q ⟩)
      → ⟨ Forces (φ ⇒̇ ψ) γ p ⟩
    implication-intro φ ψ γ p step = subst ⟨_⟩ (sym (Clauses.implication-reading φ ψ γ p))
      (λ q hq pair → snd pair q (Conditions.below-refl q (fst hq) (fst (snd hq)))
        (step q hq (fst pair)))

    implication-elim : (lem : LEM ℓ) → ∀ {n} (φ ψ : Formula K n) (γ : Vec S n)
      → Logic.Regular (Forces φ γ) → Logic.Regular (Forces ψ γ)
      → (p : S) → ⟨ Positive B z p ⟩
      → ⟨ Forces (φ ⇒̇ ψ) γ p ⟩ → ⟨ Forces φ γ p ⟩ → ⟨ Forces ψ γ p ⟩
    implication-elim lem φ ψ γ left right p positive implication antecedent =
      Logic.Regular.closed right p positive density
      where
      negative = subst ⟨_⟩ (Clauses.implication-reading φ ψ γ p) implication

      density : ⟨ Conditions.Dense (Forces ψ γ) p ⟩
      density q hq with lem (∃[ r ∶ S ] Below B R z r q ⊓ Forces ψ γ r)
      ... | yes found = found
      ... | no missing = ⊥*-rec (negative q hq
        (Logic.Regular.lower left p q (fst positive) hq antecedent ,
          λ r hr consequent → ⊥₀-rec (missing ∣ r , hr , consequent ∣₁)))

    Witnesses : ∀ {n} → Formula K (suc n) → Vec S n → S → hProp ℓ
    Witnesses φ γ p = ∃[ x ∶ S ] Name B x ⊓ Forces φ (x ∷ γ) p

    existential-from-density : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) (p : S)
      → ⟨ Conditions.Dense (Witnesses φ γ) p ⟩ → ⟨ Forces (∃̇ φ) γ p ⟩
    existential-from-density φ γ p dense = subst ⟨_⟩ (sym (Clauses.existential-reading φ γ p))
      (λ q hq all → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
        (λ { (r , hr , witnesses) → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
          (λ { (x , hx , body) → all x hx r hr body }) witnesses }) (dense q hq))

    existential-density : (lem : LEM ℓ) → ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) (p : S)
      → ⟨ Forces (∃̇ φ) γ p ⟩ → ⟨ Conditions.Dense (Witnesses φ γ) p ⟩
    existential-density lem φ γ p forced q hq with lem
      (∃[ r ∶ S ] Below B R z r q ⊓ Witnesses φ γ r)
    ... | yes found = found
    ... | no missing = ⊥*-rec (subst ⟨_⟩ (Clauses.existential-reading φ γ p) forced q hq
      (λ x hx r hr body → ⊥₀-rec (missing ∣ r , hr , ∣ x , hx , body ∣₁ ∣₁)))

    disjunction-from-density : ∀ {n} (φ ψ : Formula K n) (γ : Vec S n) (p : S)
      → ⟨ Conditions.Dense (λ q → Forces φ γ q ⊔ Forces ψ γ q) p ⟩
      → ⟨ Forces (φ ∨̇ ψ) γ p ⟩
    disjunction-from-density φ ψ γ p dense = subst ⟨_⟩
      (sym (Clauses.disjunction-reading φ ψ γ p))
      (λ q hq both → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
        (λ { (r , hr , choices) → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
          (λ { (inl left) → fst both r hr left
             ; (inr right) → snd both r hr right }) choices }) (dense q hq))

    disjunction-density : (lem : LEM ℓ) → ∀ {n} (φ ψ : Formula K n) (γ : Vec S n) (p : S)
      → ⟨ Forces (φ ∨̇ ψ) γ p ⟩
      → ⟨ Conditions.Dense (λ q → Forces φ γ q ⊔ Forces ψ γ q) p ⟩
    disjunction-density lem φ ψ γ p forced q hq with lem
      (∃[ r ∶ S ] Below B R z r q ⊓ (Forces φ γ r ⊔ Forces ψ γ r))
    ... | yes found = found
    ... | no missing = ⊥*-rec (subst ⟨_⟩ (Clauses.disjunction-reading φ ψ γ p) forced q hq
      ((λ r hr left → ⊥₀-rec (missing ∣ r , hr , ∣ inl left ∣₁ ∣₁)) ,
        λ r hr right → ⊥₀-rec (missing ∣ r , hr , ∣ inr right ∣₁ ∣₁)))
