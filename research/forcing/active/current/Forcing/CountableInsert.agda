{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.CountableInsert {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Choice 𝒮 using ( HasChoice )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE )
import Forcing.AxiomSyntax
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryFinite
import Forcing.CountableBounds
import Forcing.SetFunctions

open hPropView 𝒮

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (models : ModelsZF) (choice : HasChoice) (lem : LEM ℓ) where

  private module Numbers = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models using ( successor; successor-spec; zero-empty; zero-set )
  private module FiniteSets = Forcing.OrdinaryFinite.FromTheory 𝒮 reflect realize models lem using ( insert; insert-reading; module OnNaturals )
  private module Countable = Forcing.CountableBounds.FromTheory 𝒮 reflect realize models choice lem using ( union; union-reading; module OnNaturals )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models using ( compose; inclusion )
  open FiniteSets public using ( insert; insert-reading )

  module OnNaturals (ω : S) (natural : ⟨ NaturalNumbers ω ⟩) where

    private module Finite = FiniteSets.OnNaturals ω natural using ( finite-countable; finite-empty; finite-insert )
    private module Bounds = Countable.OnNaturals ω natural using ( countable-union-bound )

    insertion-bound : (X a : S) → ⟨ CardinalLE X ω ⟩ → ⟨ CardinalLE (insert X a) ω ⟩
    insertion-bound X a small = rec₁ ⟨ CardinalLE (insert X a) ω ⟩isProp
      (λ { (F , included) → rec₁ ⟨ CardinalLE (insert X a) ω ⟩isProp
        (λ { (G , bounded) → Functions.compose (insert X a) U ω F G included bounded }) united })
      (Functions.inclusion (insert X a) U subset)
      where
      E = Numbers.zero-set
      singleton = insert E a
      first = insert E X
      family = insert first singleton
      U = Countable.union family
      empty-finite = Finite.finite-empty E Numbers.zero-empty

      singleton-bound : ⟨ CardinalLE singleton ω ⟩
      singleton-bound = Finite.finite-countable singleton (Finite.finite-insert E a empty-finite)

      family-bound : ⟨ CardinalLE family ω ⟩
      family-bound = Finite.finite-countable family
        (Finite.finite-insert first singleton (Finite.finite-insert E X empty-finite))

      family-small : (T : S) → ⟨ T ∈ˢ family ⟩ → ⟨ CardinalLE T ω ⟩
      family-small T witness = rec₁ ⟨ CardinalLE T ω ⟩isProp
        (λ { (inl member) → rec₁ ⟨ CardinalLE T ω ⟩isProp
            (λ { (inl empty) → ⊥*-rec (Numbers.zero-empty T empty)
               ; (inr same) → subst (λ Y → ⟨ CardinalLE Y ω ⟩) (sym (reflect T X same)) small })
            (subst ⟨_⟩ (insert-reading E X T) member)
           ; (inr same) → subst (λ Y → ⟨ CardinalLE Y ω ⟩) (sym (reflect T singleton same)) singleton-bound })
        (subst ⟨_⟩ (insert-reading first singleton T) witness)

      united : ⟨ CardinalLE U ω ⟩
      united = Bounds.countable-union-bound family family-bound family-small

      X-member : ⟨ X ∈ˢ family ⟩
      X-member = subst ⟨_⟩ (sym (insert-reading first singleton X))
        ∣ inl (subst ⟨_⟩ (sym (insert-reading E X X)) ∣ inr (realize X X refl) ∣₁) ∣₁

      singleton-member : ⟨ singleton ∈ˢ family ⟩
      singleton-member = subst ⟨_⟩ (sym (insert-reading first singleton singleton))
        ∣ inr (realize singleton singleton refl) ∣₁

      subset : (x : S) → ⟨ x ∈ˢ insert X a ⟩ → ⟨ x ∈ˢ U ⟩
      subset x witness = rec₁ ⟨ x ∈ˢ U ⟩isProp
        (λ { (inl member) → subst ⟨_⟩ (sym (Countable.union-reading family x)) ∣ X , X-member , member ∣₁
           ; (inr same) → subst ⟨_⟩ (sym (Countable.union-reading family x))
               ∣ singleton , singleton-member , subst ⟨_⟩ (sym (insert-reading E a x)) ∣ inr same ∣₁ ∣₁ })
        (subst ⟨_⟩ (insert-reading X a x) witness)

    successor-bound : (X : S) → ⟨ CardinalLE X ω ⟩ → ⟨ CardinalLE (Numbers.successor X) ω ⟩
    successor-bound X small = rec₁ ⟨ CardinalLE (Numbers.successor X) ω ⟩isProp
      (λ { (F , included) → rec₁ ⟨ CardinalLE (Numbers.successor X) ω ⟩isProp
        (λ { (G , bounded) → Functions.compose (Numbers.successor X) (insert X X) ω F G included bounded })
        (insertion-bound X X small) })
      (Functions.inclusion (Numbers.successor X) (insert X X)
        (λ x member → subst ⟨_⟩ (sym (insert-reading X X x))
          (subst ⟨_⟩ (Numbers.successor-spec X x) member)))

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) (axioms Forcing.AxiomSyntax.choice) lem public
