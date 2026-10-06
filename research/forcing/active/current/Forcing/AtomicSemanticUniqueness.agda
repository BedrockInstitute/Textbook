{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.AtomicSemanticUniqueness {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.NameRecursion 𝒮 using ( Child )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; CodedComplete; _≤ᴮ_ )
open import Cubical.Induction.WellFounded using ( WellFounded )
import Forcing.NameRecursion
import Forcing.OrdinaryOperations
import Forcing.BooleanAtomicLaws
import Forcing.BooleanImplication

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) (accessible : WellFounded _∈ᵗ_) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional; hasPair; hasPower; hasSeparation; hasUnion )
  private module Recursion = Forcing.NameRecursion.WithAccessibility 𝒮 accessible using ( module PairRecursion )
  private module Values = Forcing.BooleanAtomicLaws.WithOperations 𝒮 equality-reflects equality-realizes Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( module AtAlgebra )

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) (complete : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    module Native = Values.AtAlgebra lem B L Cm complete R reading using ( child-name; children; children-reading; equality; equality-symmetric; membership; weight; weighted-equality-greatest; weighted-equality-left; weighted-equality-right; weighted-membership-least; weighted-membership-upper )
    open Forcing.BooleanImplication 𝒮 Sets.extensional B L Cm using ( _⊓ᴮ_; _⇒ᴮ_; ≤ᴮ-antisym )
    open Native using ( children; weight )

    module AtValues (E M : S → S → Pt B)
      (member-upper : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → (a : S) → ⟨ a ∈ˢ children t ⟩ → ⟨ (weight t a ⊓ᴮ E s a) ≤ᴮ M s t ⟩)
      (member-least : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → (u : Pt B)
        → ((a : S) → ⟨ a ∈ˢ children t ⟩ → ⟨ (weight t a ⊓ᴮ E s a) ≤ᴮ u ⟩) → ⟨ M s t ≤ᴮ u ⟩)
      (equality-left : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → (a : S) → ⟨ a ∈ˢ children s ⟩ → ⟨ E s t ≤ᴮ (weight s a ⇒ᴮ M a t) ⟩)
      (equality-right : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → (a : S) → ⟨ a ∈ˢ children t ⟩ → ⟨ E s t ≤ᴮ (weight t a ⇒ᴮ M a s) ⟩)
      (equality-greatest : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → (u : Pt B)
        → ((a : S) → ⟨ a ∈ˢ children s ⟩ → ⟨ u ≤ᴮ (weight s a ⇒ᴮ M a t) ⟩)
        → ((a : S) → ⟨ a ∈ˢ children t ⟩ → ⟨ u ≤ᴮ (weight t a ⇒ᴮ M a s) ⟩) → ⟨ u ≤ᴮ E s t ⟩)
      (equality-symmetric : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → E s t ≡ E t s) where

      private
        child : (s a : S) → ⟨ a ∈ˢ children s ⟩ → Child a s
        child s a = subst ⟨_⟩ (Native.children-reading s a)

        child-name : (s a : S) → ⟨ Name B s ⟩ → ⟨ a ∈ˢ children s ⟩ → ⟨ Name B a ⟩
        child-name = Native.child-name B

        row-agreement : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩
          → ((a : S) → ⟨ a ∈ˢ children t ⟩ → E s a ≡ Native.equality s a)
          → M s t ≡ Native.membership s t
        row-agreement s t hs ht agree = ≤ᴮ-antisym
          (member-least s t hs ht (Native.membership s t) (λ a ha →
            subst (λ v → ⟨ (weight t a ⊓ᴮ v) ≤ᴮ Native.membership s t ⟩) (sym (agree a ha))
              (Native.weighted-membership-upper s t hs ht a ha)))
          (Native.weighted-membership-least s t hs ht (M s t) (λ a ha →
            subst (λ v → ⟨ (weight t a ⊓ᴮ v) ≤ᴮ M s t ⟩) (agree a ha) (member-upper s t hs ht a ha)))

        Property : S → S → Type ℓ
        Property s t = ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → E s t ≡ Native.equality s t

        step : (s t : S) → ((a d : S) → Child a s → Child d t → Property a d) → Property s t
        step s t ih hs ht = ≤ᴮ-antisym
          (Native.weighted-equality-greatest s t hs ht (E s t)
            (λ a ha → subst (λ v → ⟨ E s t ≤ᴮ (weight s a ⇒ᴮ v) ⟩) (left a ha) (equality-left s t hs ht a ha))
            (λ d hd → subst (λ v → ⟨ E s t ≤ᴮ (weight t d ⇒ᴮ v) ⟩) (right d hd) (equality-right s t hs ht d hd)))
          (equality-greatest s t hs ht (Native.equality s t)
            (λ a ha → subst (λ v → ⟨ Native.equality s t ≤ᴮ (weight s a ⇒ᴮ v) ⟩) (sym (left a ha))
              (Native.weighted-equality-left s t hs ht a ha))
            (λ d hd → subst (λ v → ⟨ Native.equality s t ≤ᴮ (weight t d ⇒ᴮ v) ⟩) (sym (right d hd))
              (Native.weighted-equality-right s t hs ht d hd)))
          where
          left : (a : S) → ⟨ a ∈ˢ children s ⟩ → M a t ≡ Native.membership a t
          left a ha = row-agreement a t (child-name s a hs ha) ht
            (λ d hd → ih a d (child s a ha) (child t d hd) (child-name s a hs ha) (child-name t d ht hd))

          right : (d : S) → ⟨ d ∈ˢ children t ⟩ → M d s ≡ Native.membership d s
          right d hd = row-agreement d s (child-name t d ht hd) hs
            (λ a ha → equality-symmetric d a (child-name t d ht hd) (child-name s a hs ha)
              ∙ ih a d (child s a ha) (child t d hd) (child-name s a hs ha) (child-name t d ht hd)
              ∙ Native.equality-symmetric a d (child-name s a hs ha) (child-name t d ht hd))

      equality-agreement : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → E s t ≡ Native.equality s t
      equality-agreement = Recursion.PairRecursion.result Property step

      membership-agreement : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → M s t ≡ Native.membership s t
      membership-agreement s t hs ht = row-agreement s t hs ht
        (λ a ha → equality-agreement s a hs (child-name t a ht ha))
