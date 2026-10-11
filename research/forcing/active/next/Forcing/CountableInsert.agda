{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CountableInsert {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( isSheaf; ⟨_⟩♯; ∣_∣♯; recΩ; module Connectives )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Choice 𝒮 using ( HasChoice )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE )
import Forcing.AxiomSyntax
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryFinite
import Forcing.CountableBounds
import Forcing.SetFunctions

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (sheafS : isSheaf ℓ S) (choice : HasChoice) (nr : NullResizing ℓ) where

  private module Numbers = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models sheafS using ( successor; successor-spec; zero-empty; zero-set )
  private module FiniteSets = Forcing.OrdinaryFinite.FromTheory 𝒮 reflect realize models sheafS nr using ( insert; insert-reading; module OnNaturals )
  private module Countable = Forcing.CountableBounds.FromTheory 𝒮 reflect realize models sheafS choice nr using ( union; union-reading; module OnNaturals )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models sheafS using ( compose; inclusion )
  open FiniteSets public using ( insert; insert-reading )

  module OnNaturals (ω : S) (natural : ⟨ NaturalNumbers ω ⟩♯) where

    private module Finite = FiniteSets.OnNaturals ω natural using ( finite-countable; finite-empty; finite-insert )
    private module Bounds = Countable.OnNaturals ω natural using ( countable-union-bound )

    insertion-bound : (X a : S) → ⟨ CardinalLE X ω ⟩♯ → ⟨ CardinalLE (insert X a) ω ⟩♯
    insertion-bound X a small = recΩ (CardinalLE (insert X a) ω)
      (λ { (F , included) → recΩ (CardinalLE (insert X a) ω)
        (λ { (G , bounded) → Functions.compose (insert X a) U ω F G included bounded }) united })
      (Functions.inclusion (insert X a) U subset)
      where
      E = Numbers.zero-set
      singleton = insert E a
      first = insert E X
      family = insert first singleton
      U = Countable.union family
      empty-finite = Finite.finite-empty E Numbers.zero-empty

      singleton-bound : ⟨ CardinalLE singleton ω ⟩♯
      singleton-bound = Finite.finite-countable singleton (Finite.finite-insert E a empty-finite)

      family-bound : ⟨ CardinalLE family ω ⟩♯
      family-bound = Finite.finite-countable family
        (Finite.finite-insert first singleton (Finite.finite-insert E X empty-finite))

      family-small : (T : S) → ⟨ T ∈ˢ family ⟩♯ → ⟨ CardinalLE T ω ⟩♯
      family-small T witness = recΩ (CardinalLE T ω)
        (λ { (inl member) → recΩ (CardinalLE T ω)
            (λ { (inl empty) → ⊥*-rec (Numbers.zero-empty T empty)
               ; (inr same) → subst (λ Y → ⟨ CardinalLE Y ω ⟩♯) (sym (reflect T X same)) small })
            (subst ⟨_⟩♯ (insert-reading E X T) member)
           ; (inr same) → subst (λ Y → ⟨ CardinalLE Y ω ⟩♯) (sym (reflect T singleton same)) singleton-bound })
        (subst ⟨_⟩♯ (insert-reading first singleton T) witness)

      united : ⟨ CardinalLE U ω ⟩♯
      united = Bounds.countable-union-bound family family-bound family-small

      X-member : ⟨ X ∈ˢ family ⟩♯
      X-member = subst ⟨_⟩♯ (sym (insert-reading first singleton X))
        ∣ inl (subst ⟨_⟩♯ (sym (insert-reading E X X)) ∣ inr (realize X X refl) ∣♯) ∣♯

      singleton-member : ⟨ singleton ∈ˢ family ⟩♯
      singleton-member = subst ⟨_⟩♯ (sym (insert-reading first singleton singleton))
        ∣ inr (realize singleton singleton refl) ∣♯

      subset : (x : S) → ⟨ x ∈ˢ insert X a ⟩♯ → ⟨ x ∈ˢ U ⟩♯
      subset x witness = recΩ (x ∈ˢ U)
        (λ { (inl member) → subst ⟨_⟩♯ (sym (Countable.union-reading family x)) ∣ X , X-member , member ∣♯
           ; (inr same) → subst ⟨_⟩♯ (sym (Countable.union-reading family x))
               ∣ singleton , singleton-member , subst ⟨_⟩♯ (sym (insert-reading E a x)) ∣ inr same ∣♯ ∣♯ })
        (subst ⟨_⟩♯ (insert-reading X a x) witness)

    successor-bound : (X : S) → ⟨ CardinalLE X ω ⟩♯ → ⟨ CardinalLE (Numbers.successor X) ω ⟩♯
    successor-bound X small = recΩ (CardinalLE (Numbers.successor X) ω)
      (λ { (F , included) → recΩ (CardinalLE (Numbers.successor X) ω)
        (λ { (G , bounded) → Functions.compose (Numbers.successor X) (insert X X) ω F G included bounded })
        (insertion-bound X X small) })
      (Functions.inclusion (Numbers.successor X) (insert X X)
        (λ x member → subst ⟨_⟩♯ (sym (insert-reading X X x))
          (subst ⟨_⟩♯ (Numbers.successor-spec X x) member)))

module FromZFC (model : OrdinaryZFC) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) sheafS (axioms Forcing.AxiomSyntax.choice) nr public
