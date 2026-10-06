{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.BooleanEmpty {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Lattice; Complement; CodedComplete )
open import Forcing.AxiomSyntax using ( emptySentence )
import Forcing.BooleanValidity
import Forcing.EmptyForcing
import Forcing.OrdinaryOperations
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
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module EmptyForces = Forcing.EmptyForcing.WithOperations 𝒮 reflect realize pairing unite using ( module AtOrder )
  private module Validity = Forcing.BooleanValidity.WithOperations 𝒮 reflect realize extensional pairing separate unite power using ( module AtAlgebra )

  module AtAlgebra (lem : LEM ℓ) (B : S) (L : Lattice B) (Cm : Complement B L)
    (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q))))
    (e : S) (empty : (q : S) → ⟨ q ∈ˢ e ⟩ → ⟨ ⊥ {ℓ} ⟩) where

    private module Algebra = Validity.AtAlgebra lem B L Cm Kc R reading using ( module Order; module WithConstants )
    private module Empty = EmptyForces.AtOrder B R (fst (Lattice.⊥ᴮ L)) Algebra.Order.order e empty using ( empty-sentence-forcing )
    private module Sentences = Algebra.WithConstants ⊥₀ ⊥₀-rec ⊥₀-elim using ( top-if-forced; module Values )
    module Values = Sentences.Values using ( value; value-reading; module Compiled; module Formulas )

    abstract
      empty-top : Values.value emptySentence [] ≡ Lattice.⊤ᴮ L
      empty-top = Sentences.top-if-forced emptySentence [] (λ ()) Empty.empty-sentence-forcing

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional; hasEmpty; hasPair; hasPower; hasSeparation; hasUnion )
  private module General = WithOperations (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model) Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( module AtAlgebra )

  private
    e : S
    e = ℩ Sets.hasEmpty

    empty : (q : S) → ⟨ q ∈ˢ e ⟩ → ⟨ ⊥ {ℓ} ⟩
    empty q = subst ⟨_⟩ (℩-spec Sets.hasEmpty q)

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L)
    (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    open General.AtAlgebra lem B L Cm Kc R reading e empty public using ( module Values; empty-top )
