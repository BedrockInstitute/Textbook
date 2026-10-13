{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.AtomicBoolean {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce; MemForce )
open import Forcing.AtomicLocality 𝒮 using ( ClosedNames )
open import Forcing.AtomicRegularity 𝒮 using ( WeightsIn )
open import Forcing.Names 𝒮 using ( Name; Support )
open import Forcing.BooleanAlgebra 𝒮
  using ( Pt; Lattice; Complement; CodedComplete; _≤ᴮ_; ≤ᴮ-refl )
import Forcing.AtomicValueGraphs
import Forcing.AtomicLocality
import Forcing.AtomicRegularity
import Forcing.BooleanDensity
import Forcing.Names
open import Forcing.Stable using ( _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  module Sets = Forcing.AtomicValueGraphs.WithSeparation 𝒮 extensional separate using ( equalityConditions; equalityConditions-bounded; equalityConditions-reading; membershipConditions; membershipConditions-bounded; membershipConditions-reading )
  module Locality = Forcing.AtomicLocality.WithOperations 𝒮 reflect realize
    pairing separate unite power using ( module OnClosedNames )
  module Names = Forcing.Names.WithEquality 𝒮 reflect realize using ( name-entry; name-weights; support-closed; module WithOperations )
  module Supports = Names.WithOperations pairing unite using ( common-support )

  module AtAlgebra (B : S) (L : Lattice B)
    (Cm : Complement B L) (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))) where

    open Lattice L
    open CodedComplete Kc
    module Density = Forcing.BooleanDensity 𝒮 reflect realize extensional B L Cm Kc using ( Nonzero; module AtRelation )
    module Relation = Density.AtRelation R reading using ( below-nonzero; below-order; dense-bound; positive-below; module OnSet; module Order )
    module Regularity = Forcing.AtomicRegularity.AtOrder 𝒮 B R (fst ⊥ᴮ) Relation.Order.order using ( membership-dense; membership-lower; module ForNames )

    equalitySet : S → S → S
    equalitySet = Sets.equalityConditions B R (fst ⊥ᴮ)

    membershipSet : S → S → S
    membershipSet = Sets.membershipConditions B R (fst ⊥ᴮ)

    equalitySet-bounded : (s t : S) → ⟨ equalitySet s t ⊆ˢ B ⟩♯
    equalitySet-bounded = Sets.equalityConditions-bounded B R (fst ⊥ᴮ)

    membershipSet-bounded : (s t : S) → ⟨ membershipSet s t ⊆ˢ B ⟩♯
    membershipSet-bounded = Sets.membershipConditions-bounded B R (fst ⊥ᴮ)

    equality : S → S → Pt B
    equality s t = supᴮ (equalitySet s t) (equalitySet-bounded s t)

    membership : S → S → Pt B
    membership s t = supᴮ (membershipSet s t) (membershipSet-bounded s t)

    membership-reading : (s t : S) (p : Pt B)
      → (p ≤ᴮ membership s t) ≡ MemForce B R (fst ⊥ᴮ) (fst p) s t
    membership-reading s t = Realization.regular-reading (Regularity.membership-lower s t)
      (λ p → Regularity.membership-dense s t (fst p) (snd p))
      where
      module Realization = Relation.OnSet (membershipSet s t) (membershipSet-bounded s t)
        (λ p → MemForce B R (fst ⊥ᴮ) p s t)
        (λ p → Sets.membershipConditions-reading B R (fst ⊥ᴮ) s t (fst p)) using ( regular-reading )

    module OnClosedNames (A : S) (closed : ⟨ ClosedNames A ⟩♯) where

      module Equation = Locality.OnClosedNames B R (fst ⊥ᴮ) A closed using ( eqForce-unfold )

      module ForNames (s t : S) (hs : ⟨ s ∈ˢ A ⟩♯) (ht : ⟨ t ∈ˢ A ⟩♯)
        (left-weights : ⟨ WeightsIn B s ⟩♯) (right-weights : ⟨ WeightsIn B t ⟩♯) where

        module Regular = Regularity.ForNames s t
          (λ p → Equation.eqForce-unfold p s t hs ht) left-weights right-weights using ( equality-dense; equality-lower )
        module Realization = Relation.OnSet (equalitySet s t) (equalitySet-bounded s t)
          (λ p → EqForce B R (fst ⊥ᴮ) p s t)
          (λ p → Sets.equalityConditions-reading B R (fst ⊥ᴮ) s t (fst p)) using ( regular-reading )

        equality-reading : (p : Pt B)
          → (p ≤ᴮ equality s t) ≡ EqForce B R (fst ⊥ᴮ) (fst p) s t
        equality-reading = Realization.regular-reading Regular.equality-lower
          (λ p → Regular.equality-dense (fst p) (snd p))

    name-equality-reading : (s t : S) → ⟨ Name B s ⟩♯ → ⟨ Name B t ⟩♯ → (p : Pt B)
      → (p ≤ᴮ equality s t) ≡ EqForce B R (fst ⊥ᴮ) (fst p) s t
    name-equality-reading s t hs ht p = Ω♯≡
      (λ h → rec¬¬ (EqForce B R (fst ⊥ᴮ) (fst p) s t) (λ w → subst ⟨_⟩♯ (read w) h) (Supports.common-support B s t hs ht))
      (λ h → rec¬¬ (p ≤ᴮ equality s t) (λ w → subst ⟨_⟩♯ (sym (read w)) h) (Supports.common-support B s t hs ht))
      where
      read : Σ[ A ∶ S ] ⟨ (s ∈ˢ A) ∧̃ ((t ∈ˢ A) ∧̃ Support B A) ⟩♯ → (p ≤ᴮ equality s t) ≡ EqForce B R (fst ⊥ᴮ) (fst p) s t
      read (A , hsA , htA , supported) = OnClosedNames.ForNames.equality-reading
        A (Names.support-closed B A supported) s t hsA htA
        (Names.name-weights B s hs) (Names.name-weights B t ht) p
