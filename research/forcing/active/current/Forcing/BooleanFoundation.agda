{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.BooleanFoundation {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.EntryInduction 𝒮 using ( MembershipInduction )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Lattice; Complement; CodedComplete )
open import Forcing.AxiomSyntax using ( foundationSentence )
import Forcing.BooleanValidity
import Forcing.FoundationForcing
import Forcing.OrdinaryOperations
import Forcing.OrdinaryInduction
open import Cubical.Data.Empty using () renaming ( elim to ⊥₀-elim )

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
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
  (induction : MembershipInduction) where

  private module FoundationForces = Forcing.FoundationForcing.WithOperations 𝒮 reflect realize pairing separate unite power induction using ( module AtOrder )
  private module Validity = Forcing.BooleanValidity.WithOperations 𝒮 reflect realize extensional pairing separate unite power using ( module AtAlgebra )

  module AtAlgebra (lem : LEM ℓ) (B : S) (L : Lattice B) (Cm : Complement B L)
    (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    private module Algebra = Validity.AtAlgebra lem B L Cm Kc R reading using ( module Order; module WithConstants )
    private module Foundation = FoundationForces.AtOrder lem B R (fst (Lattice.⊥ᴮ L)) Algebra.Order.order using ( foundation-forcing )
    private module Sentences = Algebra.WithConstants ⊥₀ ⊥₀-rec ⊥₀-elim using ( top-if-forced; module Values )
    module Values = Sentences.Values using ( value; value-reading; module Compiled; module Formulas )

    abstract
      foundation-top : Values.value foundationSentence [] ≡ Lattice.⊤ᴮ L
      foundation-top = Sentences.top-if-forced foundationSentence [] (λ ()) Foundation.foundation-forcing

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional; hasPair; hasPower; hasSeparation; hasUnion )
  private module Induction = Forcing.OrdinaryInduction.FromZFC 𝒮 model lem using ( membership-induction )
  private module General = WithOperations (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model) Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower Induction.membership-induction using ( module AtAlgebra )

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L)
    (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    open General.AtAlgebra lem B L Cm Kc R reading public using ( module Values; foundation-top )
