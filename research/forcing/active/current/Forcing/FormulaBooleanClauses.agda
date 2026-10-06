{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.FormulaBooleanClauses {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; Term; con; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ¬̇_; ⊥̇; ⊤̇; ∀̇_; ∃̇_; ∀̇∈; ∃̇∈ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; CodedComplete; _≤ᴮ_; ⊆ˢ-trans )
import Forcing.FormulaBoolean
import Forcing.FormulaForcingClauses
import Forcing.BooleanPredicateClauses
import Forcing.BooleanImplication
import Forcing.AtomicBoolean
import Forcing.OrdinaryOperations

open hPropView 𝒮
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Constructor = Forcing.FormulaBoolean.WithOperations 𝒮 reflect realize extensional pairing separate unite power using ( module AtAlgebra )
  private module Atomics = Forcing.AtomicBoolean.WithOperations 𝒮 reflect realize extensional pairing separate unite power using ( module AtAlgebra )

  module AtAlgebra (lem : LEM ℓ) (B : S) (L : Lattice B)
    (Cm : Complement B L) (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    module Constructed = Constructor.AtAlgebra lem B L Cm Kc R reading
    module Atomic = Atomics.AtAlgebra lem B L Cm Kc R reading
    private module Predicates = Forcing.BooleanPredicateClauses 𝒮 lem reflect realize extensional B L Cm Kc R reading using ( false-order; meet-order; negative-order; positive-bound; positive-extensional; module Density )
    private module Syntax = Forcing.FormulaForcingClauses.AtParameters 𝒮 B R (fst (Lattice.⊥ᴮ L)) using ( N; module WithConstants )
    open Forcing.BooleanImplication 𝒮 extensional B L Cm

    module WithConstants {κ} (K : Type κ) (ι : K → S)
      (constants : (c : K) → ⟨ Name B (ι c) ⟩) where

      module Values = Constructed.WithConstants K ι constants using ( value; value-bounded; value-by-conditions; value-only; value-reading; value-total; valueFormula; module AtFilter; module Compiled; module Formulas )
      private module Forcing = Syntax.WithConstants K ι using ( disjunction-reading; existential-duality; implication-reading; negative-reading; universal-reading; module Compiled )
      private module Source = At K ι using ( ⟦_⟧ )
      open Values using ( value; value-reading )
      open Values.Formulas using ( Named )
      open Predicates using ( positive-bound; positive-extensional; negative-order; meet-order )
      open Predicates.Density using ( Nonzero )

      private
        push-named : ∀ {n} (γ : Vec S n) → Named γ → (x : S) → ⟨ Name B x ⟩ → Named (x ∷ γ)
        push-named γ named x hx zero = hx
        push-named γ named x hx (suc i) = named i

        term-name : ∀ {n} (t : Term K n) (γ : Vec S n) → Named γ → ⟨ Name B (Source.⟦ t ⟧ γ) ⟩
        term-name (con c) γ named = constants c
        term-name (var i) γ named = named i

      value-congr : ∀ {n} (φ ψ : Formula K n) (γ : Vec S n) → Named γ
        → ((p : S) → Values.Compiled.Forces φ γ p ≡ Values.Compiled.Forces ψ γ p)
        → value φ γ ≡ value ψ γ
      value-congr φ ψ γ named agree = positive-extensional (value φ γ) (value ψ γ)
        (λ p hp → value-reading φ γ named p hp ∙ agree (fst p) ∙ sym (value-reading ψ γ named p hp))

      membership-value : ∀ {n} (t u : Term K n) (γ : Vec S n) → Named γ
        → value (t ∈̇ u) γ ≡ Atomic.membership (Source.⟦ t ⟧ γ) (Source.⟦ u ⟧ γ)
      membership-value t u γ named = positive-extensional (value (t ∈̇ u) γ)
        (Atomic.membership (Source.⟦ t ⟧ γ) (Source.⟦ u ⟧ γ))
        (λ p hp → value-reading (t ∈̇ u) γ named p hp
          ∙ Values.Compiled.mem-reading t u γ (fst p)
          ∙ sym (Atomic.membership-reading (Source.⟦ t ⟧ γ) (Source.⟦ u ⟧ γ) p))

      equality-value : ∀ {n} (t u : Term K n) (γ : Vec S n) → Named γ
        → value (t ≐ u) γ ≡ Atomic.equality (Source.⟦ t ⟧ γ) (Source.⟦ u ⟧ γ)
      equality-value t u γ named = positive-extensional (value (t ≐ u) γ)
        (Atomic.equality (Source.⟦ t ⟧ γ) (Source.⟦ u ⟧ γ))
        (λ p hp → value-reading (t ≐ u) γ named p hp
          ∙ Values.Compiled.eq-reading t u γ (fst p)
          ∙ sym (Atomic.name-equality-reading (Source.⟦ t ⟧ γ) (Source.⟦ u ⟧ γ)
            (term-name t γ named) (term-name u γ named) p))

      opaque
       unfolding Forcing.Compiled.Forces Values.Compiled.Forces
       false-value : ∀ {n} (γ : Vec S n) → Named γ → value ⊥̇ γ ≡ ⊥ᴮ
       false-value γ named = positive-extensional (value ⊥̇ γ) ⊥ᴮ
         (λ p hp → value-reading ⊥̇ γ named p hp ∙ sym (Predicates.false-order p hp))

      opaque
       unfolding Forcing.Compiled.Forces Values.Compiled.Forces
       conjunction-value : ∀ {n} (φ ψ : Formula K n) (γ : Vec S n) → Named γ
         → value (φ ∧̇ ψ) γ ≡ (value φ γ ⊓ᴮ value ψ γ)
       conjunction-value φ ψ γ named = positive-extensional (value (φ ∧̇ ψ) γ) (value φ γ ⊓ᴮ value ψ γ)
         (λ p hp → value-reading (φ ∧̇ ψ) γ named p hp
           ∙ cong₂ _⊓_ (sym (value-reading φ γ named p hp)) (sym (value-reading ψ γ named p hp))
           ∙ sym (meet-order p (value φ γ) (value ψ γ)))

      negative-value : ∀ {n} (φ : Formula K n) (γ : Vec S n) → Named γ
        → value (¬̇ φ) γ ≡ (¬ᴮ value φ γ)
      negative-value φ γ named = positive-extensional (value (¬̇ φ) γ) (¬ᴮ value φ γ)
        (λ p hp → value-reading (¬̇ φ) γ named p hp ∙ Forcing.negative-reading φ γ (fst p)
          ∙ sym (negative-order (Values.Compiled.Forces φ γ) (value φ γ) (value-reading φ γ named) p hp))

      true-value : ∀ {n} (γ : Vec S n) → Named γ → value ⊤̇ γ ≡ ⊤ᴮ
      true-value γ named = negative-value ⊥̇ γ named ∙ cong ¬ᴮ_ (false-value γ named)
        ∙ sym (⊔-⊥ˡ (¬ᴮ ⊥ᴮ)) ∙ ¬-⊔ ⊥ᴮ

      implication-value : ∀ {n} (φ ψ : Formula K n) (γ : Vec S n) → Named γ
        → value (φ ⇒̇ ψ) γ ≡ (value φ γ ⇒ᴮ value ψ γ)
      implication-value φ ψ γ named = positive-extensional (value (φ ⇒̇ ψ) γ) (value φ γ ⇒ᴮ value ψ γ)
        (λ p hp → value-reading (φ ⇒̇ ψ) γ named p hp ∙ Forcing.implication-reading φ ψ γ (fst p)
          ∙ sym (negative-order P v agree p hp)
          ∙ cong (p ≤ᴮ_) (De-Morgan-⊓ (value φ γ) (¬ᴮ value ψ γ)
            ∙ cong ((¬ᴮ value φ γ) ⊔ᴮ_) (¬ᴮ-invol (value ψ γ))))
        where
        P = λ q → Values.Compiled.Forces φ γ q ⊓ Syntax.N (Values.Compiled.Forces ψ γ) q
        v = value φ γ ⊓ᴮ (¬ᴮ value ψ γ)
        agree : (p : Pt B) → ⟨ Nonzero p ⟩ → (p ≤ᴮ v) ≡ P (fst p)
        agree p hp = meet-order p (value φ γ) (¬ᴮ value ψ γ)
          ∙ cong₂ _⊓_ (value-reading φ γ named p hp)
            (negative-order (Values.Compiled.Forces ψ γ) (value ψ γ) (value-reading ψ γ named) p hp)

      disjunction-value : ∀ {n} (φ ψ : Formula K n) (γ : Vec S n) → Named γ
        → value (φ ∨̇ ψ) γ ≡ (value φ γ ⊔ᴮ value ψ γ)
      disjunction-value φ ψ γ named = positive-extensional (value (φ ∨̇ ψ) γ) (value φ γ ⊔ᴮ value ψ γ)
        (λ p hp → value-reading (φ ∨̇ ψ) γ named p hp ∙ Forcing.disjunction-reading φ ψ γ (fst p)
          ∙ sym (negative-order P v agree p hp)
          ∙ cong (p ≤ᴮ_) (De-Morgan-⊓ (¬ᴮ value φ γ) (¬ᴮ value ψ γ)
            ∙ cong₂ _⊔ᴮ_ (¬ᴮ-invol (value φ γ)) (¬ᴮ-invol (value ψ γ))))
        where
        P = λ q → Syntax.N (Values.Compiled.Forces φ γ) q ⊓ Syntax.N (Values.Compiled.Forces ψ γ) q
        v = (¬ᴮ value φ γ) ⊓ᴮ (¬ᴮ value ψ γ)
        agree : (p : Pt B) → ⟨ Nonzero p ⟩ → (p ≤ᴮ v) ≡ P (fst p)
        agree p hp = meet-order p (¬ᴮ value φ γ) (¬ᴮ value ψ γ)
          ∙ cong₂ _⊓_ (negative-order (Values.Compiled.Forces φ γ) (value φ γ) (value-reading φ γ named) p hp)
            (negative-order (Values.Compiled.Forces ψ γ) (value ψ γ) (value-reading ψ γ named) p hp)

      universal-order : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) → Named γ
        → (p : Pt B) → ⟨ Nonzero p ⟩
        → (p ≤ᴮ value (∀̇ φ) γ) ≡ (∀[ x ∶ S ] Name B x ⇒ (p ≤ᴮ value φ (x ∷ γ)))
      universal-order φ γ named p hp = ⇔toPath
        (λ h x hx → subst ⟨_⟩ (sym (value-reading φ (x ∷ γ) (push-named γ named x hx) p hp))
          (subst ⟨_⟩ (Forcing.universal-reading φ γ (fst p))
            (subst ⟨_⟩ (value-reading (∀̇ φ) γ named p hp) h) x hx))
        (λ all → subst ⟨_⟩ (sym (value-reading (∀̇ φ) γ named p hp))
          (subst ⟨_⟩ (sym (Forcing.universal-reading φ γ (fst p))) (λ x hx →
            subst ⟨_⟩ (value-reading φ (x ∷ γ) (push-named γ named x hx) p hp) (all x hx))))

      universal-lower : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) → Named γ
        → (x : S) → ⟨ Name B x ⟩ → ⟨ value (∀̇ φ) γ ≤ᴮ value φ (x ∷ γ) ⟩
      universal-lower φ γ named x hx = positive-bound (value (∀̇ φ) γ) (value φ (x ∷ γ))
        (λ p hp h → subst ⟨_⟩ (universal-order φ γ named p hp) h x hx)

      universal-greatest : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) → Named γ → (v : Pt B)
        → ((x : S) → ⟨ Name B x ⟩ → ⟨ v ≤ᴮ value φ (x ∷ γ) ⟩)
        → ⟨ v ≤ᴮ value (∀̇ φ) γ ⟩
      universal-greatest φ γ named v lower = positive-bound v (value (∀̇ φ) γ)
        (λ p hp h → subst ⟨_⟩ (sym (universal-order φ γ named p hp))
          (λ x hx → ⊆ˢ-trans h (lower x hx)))

      existential-duality : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) → Named γ
        → value (∃̇ φ) γ ≡ (¬ᴮ value (∀̇ (¬̇ φ)) γ)
      existential-duality φ γ named = value-congr (∃̇ φ) (¬̇ (∀̇ (¬̇ φ))) γ named
        (Forcing.existential-duality φ γ) ∙ negative-value (∀̇ (¬̇ φ)) γ named

      existential-upper : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) → Named γ
        → (x : S) → ⟨ Name B x ⟩ → ⟨ value φ (x ∷ γ) ≤ᴮ value (∃̇ φ) γ ⟩
      existential-upper φ γ named x hx = subst (λ w → ⟨ value φ (x ∷ γ) ≤ᴮ w ⟩)
        (sym (existential-duality φ γ named))
        (subst (λ w → ⟨ w ≤ᴮ (¬ᴮ value (∀̇ (¬̇ φ)) γ) ⟩) (¬ᴮ-invol (value φ (x ∷ γ)))
          (¬ᴮ-anti (value (∀̇ (¬̇ φ)) γ) (¬ᴮ value φ (x ∷ γ))
            (subst (λ w → ⟨ value (∀̇ (¬̇ φ)) γ ≤ᴮ w ⟩)
              (negative-value φ (x ∷ γ) (push-named γ named x hx))
              (universal-lower (¬̇ φ) γ named x hx))))

      existential-least : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) → Named γ → (v : Pt B)
        → ((x : S) → ⟨ Name B x ⟩ → ⟨ value φ (x ∷ γ) ≤ᴮ v ⟩)
        → ⟨ value (∃̇ φ) γ ≤ᴮ v ⟩
      existential-least φ γ named v upper = subst (λ w → ⟨ w ≤ᴮ v ⟩)
        (sym (existential-duality φ γ named))
        (subst (λ w → ⟨ (¬ᴮ value (∀̇ (¬̇ φ)) γ) ≤ᴮ w ⟩) (¬ᴮ-invol v)
          (¬ᴮ-anti (¬ᴮ v) (value (∀̇ (¬̇ φ)) γ)
            (universal-greatest (¬̇ φ) γ named (¬ᴮ v) (λ x hx →
              subst (λ w → ⟨ (¬ᴮ v) ≤ᴮ w ⟩)
                (sym (negative-value φ (x ∷ γ) (push-named γ named x hx)))
                (¬ᴮ-anti (value φ (x ∷ γ)) v (upper x hx))))))

      bounded-universal-value : ∀ {n} (t : Term K n) (φ : Formula K (suc n)) (γ : Vec S n)
        → value (∀̇∈ t φ) γ ≡ value (∀̇ ((var zero ∈̇ Values.Compiled.weaken t) ⇒̇ φ)) γ
      bounded-universal-value t φ γ = Values.value-by-conditions _ γ _ γ refl

      bounded-existential-value : ∀ {n} (t : Term K n) (φ : Formula K (suc n)) (γ : Vec S n)
        → value (∃̇∈ t φ) γ ≡ value (∃̇ ((var zero ∈̇ Values.Compiled.weaken t) ∧̇ φ)) γ
      bounded-existential-value t φ γ = Values.value-by-conditions _ γ _ γ refl

module FromZFC (model : OrdinaryZFC) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional; hasPair; hasPower; hasSeparation; hasUnion )
  open WithOperations (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model)
    Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower public
