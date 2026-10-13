{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.FormulaRegularity {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; Term; con; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce; MemForce )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.FormulaCode
import Forcing.Logic
import Forcing.AtomicEquivalence
import Forcing.AtomicRegularity
import Forcing.OrdinaryOperations
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1) → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Equivalence = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Equality = Equivalence.AtOrder B R z order using ( equality-dense; equality-lower )
    private module Membership = Forcing.AtomicRegularity.AtOrder 𝒮 B R z order using ( membership-dense; membership-lower )
    module Logic = Forcing.Logic.AtOrder 𝒮 B R z order
    module Codes = Logic.Codes
    open Logic.Codes using ( Neg; Imp; All )
    open Logic using ( Regular; implication-regular; negative-regular; conjunction-regular; false-regular; all-regular )

    module WithConstants {κ} (K : Type κ) (ι : K → S) (constants : (c : K) → ⟨ Name B (ι c) ⟩♯) where

      module Compiled = Forcing.FormulaCode.Parameters.WithConstants 𝒮 B R z K ι
      open Compiled using ( Forces; weaken )
      private module Source = At K ι using ( ⟦_⟧ )

      Named : ∀ {n} → Vec S n → Type (ℓ-suc ℓ)
      Named γ = ∀ i → ⟨ Name B (lookup i γ) ⟩♯

      private
        push : ∀ {n} (γ : Vec S n) → Named γ → (x : S) → ⟨ Name B x ⟩♯ → Named (x ∷ γ)
        push γ named x hx zero = hx
        push γ named x hx (suc i) = named i

        term-name : ∀ {n} (t : Term K n) (γ : Vec S n) → Named γ → ⟨ Name B (Source.⟦ t ⟧ γ) ⟩♯
        term-name (con c) γ named = constants c
        term-name (var i) γ named = named i

        mem-regular : (s t : S) → Regular (λ p → MemForce B R z p s t)
        mem-regular s t = record
          { lower = Membership.membership-lower s t
          ; closed = λ p hp → Membership.membership-dense s t p (fst hp) }

        eq-regular : (s t : S) → ⟨ Name B s ⟩♯ → ⟨ Name B t ⟩♯ → Regular (λ p → EqForce B R z p s t)
        eq-regular s t hs ht = record
          { lower = Equality.equality-lower s t hs ht
          ; closed = λ p hp → Equality.equality-dense s t hs ht p (fst hp) }

      private
        Mem : ∀ {n} → Term K n → Vec S n → S → S → Ω♯ (ℓ-suc ℓ)
        Mem t γ x q = MemForce B R z q x (Source.⟦ weaken t ⟧ (x ∷ γ))

        Both : ∀ {n} → Term K n → Formula K (suc n) → Vec S n → S → S → Ω♯ (ℓ-suc ℓ)
        Both t φ γ x r = Mem t γ x r ∧̃ Forces φ (x ∷ γ) r

      opaque
        unfolding Forces

        regular : ∀ {n} (φ : Formula K n) (γ : Vec S n) → Named γ → Regular (Forces φ γ)
        regular (t ∈̇ u) γ named = mem-regular (Source.⟦ t ⟧ γ) (Source.⟦ u ⟧ γ)
        regular (t ≐ u) γ named = eq-regular (Source.⟦ t ⟧ γ) (Source.⟦ u ⟧ γ) (term-name t γ named) (term-name u γ named)
        regular (φ ∧̇ ψ) γ named = conjunction-regular (Forces φ γ) (Forces ψ γ) (regular φ γ named) (regular ψ γ named)
        regular (φ ∨̇ ψ) γ named = negative-regular (λ q → Neg (Forces φ γ) q ∧̃ Neg (Forces ψ γ) q)
          (Regular.lower (conjunction-regular (Neg (Forces φ γ)) (Neg (Forces ψ γ))
            (negative-regular (Forces φ γ) (Regular.lower (regular φ γ named)))
            (negative-regular (Forces ψ γ) (Regular.lower (regular ψ γ named)))))
        regular (φ ⇒̇ ψ) γ named = implication-regular (Forces φ γ) (Forces ψ γ)
          (Regular.lower (regular φ γ named)) (regular ψ γ named)
        regular ⊥̇ γ named = false-regular
        regular (∃̇ φ) γ named = negative-regular (λ q → All (λ x → Neg (Forces φ (x ∷ γ)) q))
          (Regular.lower (all-regular (λ x → Neg (Forces φ (x ∷ γ))) λ x hx →
            negative-regular (Forces φ (x ∷ γ)) (Regular.lower (regular φ (x ∷ γ) (push γ named x hx)))))
        regular (∀̇ φ) γ named = all-regular (λ x → Forces φ (x ∷ γ)) λ x hx → regular φ (x ∷ γ) (push γ named x hx)
        regular (∀̇∈ t φ) γ named = all-regular (λ x → Imp (Mem t γ x) (Forces φ (x ∷ γ))) λ x hx →
          implication-regular (Mem t γ x) (Forces φ (x ∷ γ))
            (Membership.membership-lower x (Source.⟦ weaken t ⟧ (x ∷ γ))) (regular φ (x ∷ γ) (push γ named x hx))
        regular (∃̇∈ t φ) γ named = negative-regular (λ q → All (λ x → Neg (Both t φ γ x) q))
          (Regular.lower (all-regular (λ x → Neg (Both t φ γ x)) λ x hx → negative-regular (Both t φ γ x)
            (Regular.lower (conjunction-regular (Mem t γ x) (Forces φ (x ∷ γ)) (mem-regular x (Source.⟦ weaken t ⟧ (x ∷ γ)))
              (regular φ (x ∷ γ) (push γ named x hx))))))

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasPair; hasPower; hasSeparation; hasUnion )
  open WithOperations (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model)
    Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower public
