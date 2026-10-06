{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.AtomicEvaluatorAlignment {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.NameRecursion 𝒮 using ( Child; isPropChild )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; CodedComplete; _≤ᴮ_ )
open import Compatibility.CardinalSyntax 𝒮 using ( ⋁ )
open import Cubical.Induction.WellFounded using ( WellFounded )
import Forcing.OrdinaryOperations
import Forcing.NameRecursion
import Forcing.BooleanImplication
import Compatibility.AtomicRecursion
import Forcing.NameSupportAlignment
import Forcing.AtomicSemanticUniqueness

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) (accessible : WellFounded _∈ᵗ_) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional )
  private module Recursion = Forcing.NameRecursion.WithAccessibility 𝒮 accessible using ( module PairRecursion )
  private module Supports = Forcing.NameSupportAlignment.FromZFC 𝒮 model using ( module AtWeights )
  private module Historical = Compatibility.AtomicRecursion.WithEquality 𝒮 equality-reflects equality-realizes Sets.extensional using ( module Atomic )
  private module Uniqueness = Forcing.AtomicSemanticUniqueness.FromZFC 𝒮 model lem accessible using ( module AtAlgebra )

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) (complete : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    private module Support = Supports.AtWeights B using ( support; support-agreement; support-out; module AtAlgebra )
    private module Weight = Support.AtAlgebra L complete using ( weight; weight-agreement )
    private module Compare = Uniqueness.AtAlgebra B L Cm complete R reading using ( module AtValues; module Native )
    module Native = Compare.Native using ( children; weight )
    open Forcing.BooleanImplication 𝒮 Sets.extensional B L Cm using ( _⊓ᴮ_; _⇒ᴮ_ )

    module AtImages
      (attain : (a : S) (f : Pt a → Pt B) → S)
      (attain-sub : (a : S) (f : Pt a → Pt B) → ⟨ attain a f ⊆ˢ B ⟩)
      (attain-spec : (a : S) (f : Pt a → Pt B) (b : S)
        → (b ∈ˢ attain a f) ≡ ⋁ S (λ x → ⋁ ⟨ x ∈ˢ a ⟩ (λ h → b ≈ˢ fst (f (x , h))))) where

      module Old = Historical.Atomic B L Cm complete attain attain-sub attain-spec
        Child isPropChild Recursion.PairRecursion.result Recursion.PairRecursion.computation
        Support.support Support.support-out Weight.weight using ( _∈ᴮ_; _≈ᴮ_; ∈ᴮ-lub; ∈ᴮ-ub; ≈ᴮ-glb; ≈ᴮ-lbʳ; ≈ᴮ-lbˡ; ≈ᴮ-sym )

      private
        into-support : (n : S) → ⟨ Name B n ⟩ → (x : S)
          → ⟨ x ∈ˢ Native.children n ⟩ → ⟨ x ∈ˢ Support.support n ⟩
        into-support n hn x = subst (λ a → ⟨ x ∈ˢ a ⟩) (sym (Support.support-agreement n hn))

        out-of-support : (n : S) → ⟨ Name B n ⟩ → (x : S)
          → ⟨ x ∈ˢ Support.support n ⟩ → ⟨ x ∈ˢ Native.children n ⟩
        out-of-support n hn x = subst (λ a → ⟨ x ∈ˢ a ⟩) (Support.support-agreement n hn)

        member-upper : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩
          → (a : S) → ⟨ a ∈ˢ Native.children t ⟩
          → ⟨ (Native.weight t a ⊓ᴮ (Old._≈ᴮ_ s a)) ≤ᴮ (Old._∈ᴮ_ s t) ⟩
        member-upper s t hs ht a ha =
          subst (λ w → ⟨ (w ⊓ᴮ (Old._≈ᴮ_ s a)) ≤ᴮ (Old._∈ᴮ_ s t) ⟩) (Weight.weight-agreement t a)
            (Old.∈ᴮ-ub s t a (into-support t ht a ha))

        member-least : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → (u : Pt B)
          → ((a : S) → ⟨ a ∈ˢ Native.children t ⟩
            → ⟨ (Native.weight t a ⊓ᴮ (Old._≈ᴮ_ s a)) ≤ᴮ u ⟩)
          → ⟨ (Old._∈ᴮ_ s t) ≤ᴮ u ⟩
        member-least s t hs ht u bound = Old.∈ᴮ-lub s t u (λ a ha →
          subst (λ w → ⟨ (w ⊓ᴮ (Old._≈ᴮ_ s a)) ≤ᴮ u ⟩) (sym (Weight.weight-agreement t a))
            (bound a (out-of-support t ht a ha)))

        equality-left : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩
          → (a : S) → ⟨ a ∈ˢ Native.children s ⟩
          → ⟨ (Old._≈ᴮ_ s t) ≤ᴮ (Native.weight s a ⇒ᴮ (Old._∈ᴮ_ a t)) ⟩
        equality-left s t hs ht a ha =
          subst (λ w → ⟨ (Old._≈ᴮ_ s t) ≤ᴮ (w ⇒ᴮ (Old._∈ᴮ_ a t)) ⟩) (Weight.weight-agreement s a)
            (Old.≈ᴮ-lbˡ s t a (into-support s hs a ha))

        equality-right : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩
          → (a : S) → ⟨ a ∈ˢ Native.children t ⟩
          → ⟨ (Old._≈ᴮ_ s t) ≤ᴮ (Native.weight t a ⇒ᴮ (Old._∈ᴮ_ a s)) ⟩
        equality-right s t hs ht a ha =
          subst (λ w → ⟨ (Old._≈ᴮ_ s t) ≤ᴮ (w ⇒ᴮ (Old._∈ᴮ_ a s)) ⟩) (Weight.weight-agreement t a)
            (Old.≈ᴮ-lbʳ s t a (into-support t ht a ha))

        equality-greatest : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → (u : Pt B)
          → ((a : S) → ⟨ a ∈ˢ Native.children s ⟩
            → ⟨ u ≤ᴮ (Native.weight s a ⇒ᴮ (Old._∈ᴮ_ a t)) ⟩)
          → ((a : S) → ⟨ a ∈ˢ Native.children t ⟩
            → ⟨ u ≤ᴮ (Native.weight t a ⇒ᴮ (Old._∈ᴮ_ a s)) ⟩)
          → ⟨ u ≤ᴮ (Old._≈ᴮ_ s t) ⟩
        equality-greatest s t hs ht u left right = Old.≈ᴮ-glb s t u
          (λ a ha → subst (λ w → ⟨ u ≤ᴮ (w ⇒ᴮ (Old._∈ᴮ_ a t)) ⟩) (sym (Weight.weight-agreement s a))
            (left a (out-of-support s hs a ha)))
          (λ a ha → subst (λ w → ⟨ u ≤ᴮ (w ⇒ᴮ (Old._∈ᴮ_ a s)) ⟩) (sym (Weight.weight-agreement t a))
            (right a (out-of-support t ht a ha)))

      private module Agreement = Compare.AtValues Old._≈ᴮ_ Old._∈ᴮ_ member-upper member-least equality-left equality-right equality-greatest (λ s t _ _ → Old.≈ᴮ-sym s t) using ( equality-agreement; membership-agreement )

      open Agreement public using ( equality-agreement; membership-agreement )
