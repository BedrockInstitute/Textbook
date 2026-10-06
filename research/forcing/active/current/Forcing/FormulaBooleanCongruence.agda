{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.FormulaBooleanCongruence {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; CodedComplete; _≤ᴮ_; ≤ᴮ-refl; ⊆ˢ-trans )
import Forcing.FormulaBoolean
import Forcing.FormulaCongruence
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
  private module Replacement = Forcing.FormulaCongruence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )

  module AtAlgebra (lem : LEM ℓ) (B : S) (L : Lattice B)
    (Cm : Complement B L) (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    module Atomic = Atomics.AtAlgebra lem B L Cm Kc R reading using ( equality; name-equality-reading )
    private module Predicates = Forcing.BooleanPredicateClauses 𝒮 lem reflect realize extensional B L Cm Kc R reading using ( positive-bound; module Relation )
    module Congruence = Replacement.AtOrder B R (fst (Lattice.⊥ᴮ L)) Predicates.Relation.Order.order using ( module Equality; module WithConstants )
    private module Constructed = Constructor.AtAlgebra lem B L Cm Kc R reading using ( module WithConstants )
    open Forcing.BooleanImplication 𝒮 extensional B L Cm

    module WithConstants {κ} (K : Type κ) (ι : K → S)
      (constants : (c : K) → ⟨ Name B (ι c) ⟩) where

      module Values = Constructed.WithConstants K ι constants using ( value; value-only; value-reading; module Compiled; module Formulas )
      module Formulas = Congruence.WithConstants K ι constants using ( Equated; Named; forces-congr-below )
      open Values using ( value; value-reading )
      open Values.Formulas using ( Named )

      Equated : ∀ {n} → Pt B → Vec S n → Vec S n → Type ℓ
      Equated {n} p γ δ = (i : Fin n) → ⟨ p ≤ᴮ Atomic.equality (lookup i γ) (lookup i δ) ⟩

      private
        equated-forcing : ∀ {n} (p : Pt B) (γ δ : Vec S n) → Named γ → Named δ
          → Equated p γ δ → Formulas.Equated (fst p) γ δ
        equated-forcing p γ δ left right equal i = subst ⟨_⟩
          (Atomic.name-equality-reading (lookup i γ) (lookup i δ) (left i) (right i) p) (equal i)

        reverse-equated : ∀ {n} (p : Pt B) (γ δ : Vec S n) → Named γ → Named δ
          → Equated p γ δ → Equated p δ γ
        reverse-equated p γ δ left right equal i = subst ⟨_⟩
          (sym (Atomic.name-equality-reading (lookup i δ) (lookup i γ) (right i) (left i) p))
          (Congruence.Equality.symmetric (fst p) (lookup i γ) (lookup i δ) (left i) (right i)
            (equated-forcing p γ δ left right equal i))

      value-substitution : ∀ {n} (φ : Formula K n) (γ δ : Vec S n) → Named γ → Named δ
        → (p : Pt B) → Equated p γ δ → ⟨ (p ⊓ᴮ value φ γ) ≤ᴮ value φ δ ⟩
      value-substitution φ γ δ left right p equal = Predicates.positive-bound
        (p ⊓ᴮ value φ γ) (value φ δ) (λ q hq under →
          subst ⟨_⟩ (sym (value-reading φ δ right q hq))
            (subst ⟨_⟩ (Formulas.forces-congr-below φ γ δ left right (fst p) (snd p)
              (equated-forcing p γ δ left right equal) (fst q)
              (Predicates.Relation.positive-below q p hq (⊆ˢ-trans under (⊓-lb₁ p (value φ γ)))))
              (subst ⟨_⟩ (value-reading φ γ left q hq) (⊆ˢ-trans under (⊓-lb₂ p (value φ γ))))))

      value-congr-under : ∀ {n} (φ : Formula K n) (γ δ : Vec S n) → Named γ → Named δ
        → (p : Pt B) → Equated p γ δ → (p ⊓ᴮ value φ γ) ≡ (p ⊓ᴮ value φ δ)
      value-congr-under φ γ δ left right p equal = ≤ᴮ-antisym
        (⊓-glb p (value φ δ) (p ⊓ᴮ value φ γ) (⊓-lb₁ p (value φ γ))
          (value-substitution φ γ δ left right p equal))
        (⊓-glb p (value φ γ) (p ⊓ᴮ value φ δ) (⊓-lb₁ p (value φ δ))
          (value-substitution φ δ γ right left p (reverse-equated p γ δ left right equal)))

      value-congr : ∀ {n} (φ : Formula K n) (γ δ : Vec S n) → Named γ → Named δ
        → Equated ⊤ᴮ γ δ → value φ γ ≡ value φ δ
      value-congr φ γ δ left right equal = sym (⊓-comm ⊤ᴮ (value φ γ) ∙ ⊓-⊤ (value φ γ))
        ∙ value-congr-under φ γ δ left right ⊤ᴮ equal
        ∙ (⊓-comm ⊤ᴮ (value φ δ) ∙ ⊓-⊤ (value φ δ))

      private
        push-named : ∀ {n} (γ : Vec S n) → Named γ → (x : S) → ⟨ Name B x ⟩ → Named (x ∷ γ)
        push-named γ named x hx zero = hx
        push-named γ named x hx (suc i) = named i

        unary-equated : ∀ {n} (γ : Vec S n) → Named γ → (p : Pt B) (s t : S)
          → ⟨ p ≤ᴮ Atomic.equality s t ⟩ → Equated p (s ∷ γ) (t ∷ γ)
        unary-equated γ named p s t equal zero = equal
        unary-equated γ named p s t equal (suc i) = subst ⟨_⟩
          (sym (Atomic.name-equality-reading (lookup i γ) (lookup i γ) (named i) (named i) p))
          (Congruence.Equality.reflexive (fst p) (lookup i γ) (snd p) (named i))

      unary-substitution : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) → Named γ
        → (p : Pt B) (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩
        → ⟨ p ≤ᴮ Atomic.equality s t ⟩ → ⟨ (p ⊓ᴮ value φ (s ∷ γ)) ≤ᴮ value φ (t ∷ γ) ⟩
      unary-substitution φ γ named p s t hs ht equal = value-substitution φ (s ∷ γ) (t ∷ γ)
        (push-named γ named s hs) (push-named γ named t ht) p (unary-equated γ named p s t equal)

      unary-equality-bound : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) → Named γ
        → (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩
        → ⟨ (Atomic.equality s t ⊓ᴮ value φ (s ∷ γ)) ≤ᴮ value φ (t ∷ γ) ⟩
      unary-equality-bound φ γ named s t hs ht = unary-substitution φ γ named
        (Atomic.equality s t) s t hs ht (≤ᴮ-refl (Atomic.equality s t))

module FromZFC (model : OrdinaryZFC) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional; hasPair; hasPower; hasSeparation; hasUnion )
  open WithOperations (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model)
    Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower public
