{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.FormulaRegularity {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax
  using ( Formula; Term; con; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce; MemForce )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.FormulaCode 𝒮 using ( negCode; impCode; allCode )
import Forcing.FormulaCode
import Forcing.Logic
import Forcing.ConditionOrder
import Forcing.AtomicEquivalence
import Forcing.AtomicRegularity
import Forcing.OrdinaryOperations

open hPropView 𝒮
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Equivalence = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Equality = Equivalence.AtOrder B R z order using ( equality-dense; equality-lower; symmetric )
    private module Membership = Forcing.AtomicRegularity.AtOrder 𝒮 B R z order using ( membership-dense; membership-lower )
    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Neg )
    module Codes = Forcing.FormulaCode.Parameters 𝒮 B R z using ( Code; all-reading; empty-constants; neg-reading; module WithConstants; frame )
    module Logic = Forcing.Logic.AtOrder 𝒮 B R z order
    open Logic using ( Regular )

    private
      regular-congr : (P Q : S → hProp ℓ)
        → ((p : S) → P p ≡ Q p) → Regular P → Regular Q
      regular-congr P Q path = subst Regular (funExt path)

      code-negative : ∀ {n} (C : Formula S (4 + n)) (γ : Vec S n)
        → Regular (Codes.Code C γ) → Regular (Codes.Code (negCode C) γ)
      code-negative C γ certificate = regular-congr
        (Conditions.Neg (Codes.Code C γ)) (Codes.Code (negCode C) γ)
        (λ p → sym (Codes.neg-reading C γ p))
        (Logic.negative-regular (Codes.Code C γ) (Regular.lower certificate))

      code-conjunction : ∀ {n} (C D : Formula S (4 + n)) (γ : Vec S n)
        → Regular (Codes.Code C γ) → Regular (Codes.Code D γ)
        → Regular (Codes.Code (C ∧̇ D) γ)
      code-conjunction C D γ = Logic.conjunction-regular (Codes.Code C γ) (Codes.Code D γ)

      code-implication : ∀ {n} (C D : Formula S (4 + n)) (γ : Vec S n)
        → Regular (Codes.Code C γ) → Regular (Codes.Code D γ)
        → Regular (Codes.Code (impCode C D) γ)
      code-implication C D γ left right = code-negative (C ∧̇ negCode D) γ
        (code-conjunction C (negCode D) γ left (code-negative D γ right))

      code-all : ∀ {n} (C : Formula S (5 + n)) (γ : Vec S n)
        → ((x : S) → ⟨ Name B x ⟩ → Regular (Codes.Code C (x ∷ γ)))
        → Regular (Codes.Code (allCode C) γ)
      code-all C γ family = regular-congr
        (Logic.AllNames (λ x → Codes.Code C (x ∷ γ))) (Codes.Code (allCode C) γ)
        (λ p → sym (Codes.all-reading C γ p))
        (Logic.all-regular (λ x → Codes.Code C (x ∷ γ)) family)

      code-exists : ∀ {n} (C : Formula S (5 + n)) (γ : Vec S n)
        → ((x : S) → ⟨ Name B x ⟩ → Regular (Codes.Code C (x ∷ γ)))
        → Regular (Codes.Code (negCode (allCode (negCode C))) γ)
      code-exists C γ family = code-negative (allCode (negCode C)) γ
        (code-all (negCode C) γ (λ x hx → code-negative C (x ∷ γ) (family x hx)))

    module WithConstants {κ} (K : Type κ) (ι : K → S)
      (constants : (c : K) → ⟨ Name B (ι c) ⟩) where

      module Compiled = Codes.WithConstants K ι
      private module Source = At K ι using ( ⟦_⟧ )

      Named : ∀ {n} → Vec S n → Type ℓ
      Named γ = ∀ i → ⟨ Name B (lookup i γ) ⟩

      private
        push-named : ∀ {n} (γ : Vec S n) → Named γ
          → (x : S) → ⟨ Name B x ⟩ → Named (x ∷ γ)
        push-named γ named x hx zero = hx
        push-named γ named x hx (suc i) = named i

        term-name : ∀ {n} (t : Term K n) (γ : Vec S n) → Named γ → ⟨ Name B (Source.⟦ t ⟧ γ) ⟩
        term-name (con c) γ named = constants c
        term-name (var i) γ named = named i

        mem-regular : ∀ {n} (t u : Term K n) (γ : Vec S n)
          → Regular (Codes.Code (Compiled.memCode t u) γ)
        mem-regular t u γ = regular-congr
          (λ p → MemForce B R z p (Source.⟦ t ⟧ γ) (Source.⟦ u ⟧ γ))
          (Codes.Code (Compiled.memCode t u) γ)
          (λ p → sym (Compiled.code-mem-reading t u γ p))
          (record
            { lower = Membership.membership-lower (Source.⟦ t ⟧ γ) (Source.⟦ u ⟧ γ)
            ; closed = λ p hp → Membership.membership-dense (Source.⟦ t ⟧ γ) (Source.⟦ u ⟧ γ) p (fst hp)
            })

        eq-regular : ∀ {n} (t u : Term K n) (γ : Vec S n) → Named γ
          → Regular (Codes.Code (Compiled.eqCode t u) γ)
        eq-regular t u γ named = regular-congr
          (λ p → EqForce B R z p (Source.⟦ t ⟧ γ) (Source.⟦ u ⟧ γ))
          (Codes.Code (Compiled.eqCode t u) γ)
          (λ p → sym (Compiled.code-eq-reading t u γ p))
          (record
            { lower = Equality.equality-lower (Source.⟦ t ⟧ γ) (Source.⟦ u ⟧ γ)
                (term-name t γ named) (term-name u γ named)
            ; closed = λ p hp → Equality.equality-dense (Source.⟦ t ⟧ γ) (Source.⟦ u ⟧ γ)
                (term-name t γ named) (term-name u γ named) p (fst hp)
            })

      opaque
       unfolding Compiled.Forces
       regular : ∀ {n} (φ : Formula K n) (γ : Vec S n) → Named γ → Regular (Compiled.Forces φ γ)
       regular (t ∈̇ u) γ named = mem-regular t u γ
       regular (t ≐ u) γ named = eq-regular t u γ named
       regular (φ ∧̇ ψ) γ named = code-conjunction (Compiled.forceCode φ) (Compiled.forceCode ψ) γ
         (regular φ γ named) (regular ψ γ named)
       regular (φ ∨̇ ψ) γ named = code-negative (negCode (Compiled.forceCode φ) ∧̇ negCode (Compiled.forceCode ψ)) γ
         (code-conjunction (negCode (Compiled.forceCode φ)) (negCode (Compiled.forceCode ψ)) γ
           (code-negative (Compiled.forceCode φ) γ (regular φ γ named))
           (code-negative (Compiled.forceCode ψ) γ (regular ψ γ named)))
       regular (φ ⇒̇ ψ) γ named = code-implication (Compiled.forceCode φ) (Compiled.forceCode ψ) γ
         (regular φ γ named) (regular ψ γ named)
       regular ⊥̇ γ named = Logic.false-regular
       regular (∃̇ φ) γ named = code-exists (Compiled.forceCode φ) γ
         (λ x hx → regular φ (x ∷ γ) (push-named γ named x hx))
       regular (∀̇ φ) γ named = code-all (Compiled.forceCode φ) γ
         (λ x hx → regular φ (x ∷ γ) (push-named γ named x hx))
       regular (∀̇∈ t φ) γ named = code-all
         (impCode (Compiled.memCode (var zero) (Compiled.weaken t)) (Compiled.forceCode φ)) γ
         (λ x hx → code-implication (Compiled.memCode (var zero) (Compiled.weaken t)) (Compiled.forceCode φ)
           (x ∷ γ) (mem-regular (var zero) (Compiled.weaken t) (x ∷ γ))
           (regular φ (x ∷ γ) (push-named γ named x hx)))
       regular (∃̇∈ t φ) γ named = code-exists
         (Compiled.memCode (var zero) (Compiled.weaken t) ∧̇ Compiled.forceCode φ) γ
         (λ x hx → code-conjunction (Compiled.memCode (var zero) (Compiled.weaken t)) (Compiled.forceCode φ)
           (x ∷ γ) (mem-regular (var zero) (Compiled.weaken t) (x ∷ γ))
           (regular φ (x ∷ γ) (push-named γ named x hx)))

module FromZFC (model : OrdinaryZFC) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( hasPair; hasPower; hasSeparation; hasUnion; hasReplacement )
  open WithOperations (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model)
    Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower public
