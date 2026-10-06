{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.AtomicAgreement {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce; MemForce )
open import Forcing.AtomicLocality 𝒮 using ( ClosedNames )
open import Cubical.Induction.WellFounded using ( WellFounded )
import Forcing.AtomicLocality
import Forcing.AtomicRecursion

open hPropView 𝒮
open At S id using ( _⊨_ )

Supports : S → S → hProp ℓ
Supports s t = ∃[ A ∶ S ] ClosedNames A ⊓ ((s ∈ˢ A) ⊓ (t ∈ˢ A))

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
  (accessible : WellFounded _∈ᵗ_)
  (supports : (s t : S) → ⟨ Supports s t ⟩) where

  module Locality = Forcing.AtomicLocality.WithOperations 𝒮 reflect realize
    pairing separate unite power using ( module OnClosedNames )

  module AtOrder (B R z : S) where

    module Clauses = Forcing.AtomicRecursion.AtOrder 𝒮 B R z using ( EqualityClause; membership-agree; module WithAccessibility )
    module Evaluation = Clauses.WithAccessibility accessible using ( equality; membership; unique )

    finite-equation : (p s t : S)
      → EqForce B R z p s t ≡ Clauses.EqualityClause (EqForce B R z) p s t
    finite-equation p s t = rec₁
      (isSetHProp (EqForce B R z p s t) (Clauses.EqualityClause (EqForce B R z) p s t))
      (λ { (A , closed , hs , ht) →
        Locality.OnClosedNames.eqForce-unfold B R z A closed p s t hs ht }) (supports s t)

    equality-agreement : (p s t : S)
      → EqForce B R z p s t ≡ Evaluation.equality p s t
    equality-agreement = Evaluation.unique (EqForce B R z) finite-equation

    membership-agreement : (p s t : S)
      → MemForce B R z p s t ≡ Evaluation.membership p s t
    membership-agreement = Clauses.membership-agree (EqForce B R z) Evaluation.equality
      equality-agreement
