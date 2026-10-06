{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.BooleanValidity {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt≡; isSetPt; Lattice; Complement; CodedComplete; _≤ᴮ_ )
import Forcing.BooleanPredicateClauses
import Forcing.FormulaBooleanClauses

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

  private module Clauses = Forcing.FormulaBooleanClauses.WithOperations 𝒮 reflect realize extensional pairing separate unite power using ( module AtAlgebra )

  module AtAlgebra (lem : LEM ℓ) (B : S) (L : Lattice B) (Cm : Complement B L)
    (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    private module Predicates = Forcing.BooleanPredicateClauses 𝒮 lem reflect realize extensional B L Cm Kc R reading using ( positive-extensional; module Relation )
    private module Logical = Clauses.AtAlgebra lem B L Cm Kc R reading using ( module WithConstants )
    module Order = Predicates.Relation.Order using ( order )

    module WithConstants {κ} (K : Type κ) (ι : K → S)
      (constants : (c : K) → ⟨ Name B (ι c) ⟩) where

      private module Formulas = Logical.WithConstants K ι constants using ( module Values )
      module Values = Formulas.Values using ( value; value-reading; module Compiled; module Formulas )
      module Compiled = Values.Compiled
      open Values.Formulas using ( Named )

      abstract
        top-if-forced : ∀ {n} (φ : Formula K n) (γ : Vec S n) → Named γ
          → ((p : S) → ⟨ Positive B (fst (Lattice.⊥ᴮ L)) p ⟩ → ⟨ Compiled.Forces φ γ p ⟩)
          → Values.value φ γ ≡ Lattice.⊤ᴮ L
        top-if-forced φ γ named forced = Predicates.positive-extensional (Values.value φ γ) (Lattice.⊤ᴮ L)
          (λ p positive → ⇔toPath (λ _ → Lattice.⊤-greatest L p)
            (λ _ → subst ⟨_⟩ (sym (Values.value-reading φ γ named p positive))
              (forced (fst p) (snd p , λ same → positive
                (Pt≡ {u = p} {v = Lattice.⊥ᴮ L} (reflect (fst p) (fst (Lattice.⊥ᴮ L)) same))))))

        forced-from-top : ∀ {n} (φ : Formula K n) (γ : Vec S n) → Named γ
          → Values.value φ γ ≡ Lattice.⊤ᴮ L
          → (p : S) → ⟨ Positive B (fst (Lattice.⊥ᴮ L)) p ⟩ → ⟨ Compiled.Forces φ γ p ⟩
        forced-from-top φ γ named top p positive = subst ⟨_⟩
          (Values.value-reading φ γ named (p , fst positive)
            (λ same → snd positive (realize p (fst (Lattice.⊥ᴮ L)) (cong fst same))))
          (subst (λ v → ⟨ (p , fst positive) ≤ᴮ v ⟩) (sym top)
            (Lattice.⊤-greatest L (p , fst positive)))
        validity-reading : ∀ {n} (φ : Formula K n) (γ : Vec S n) → Named γ
          → ((Values.value φ γ ≡ Lattice.⊤ᴮ L) , isSetPt B (Values.value φ γ) (Lattice.⊤ᴮ L))
            ≡ (∀[ p ∶ S ] Positive B (fst (Lattice.⊥ᴮ L)) p ⇒ Compiled.Forces φ γ p)
        validity-reading φ γ named = ⇔toPath
          (forced-from-top φ γ named) (top-if-forced φ γ named)
