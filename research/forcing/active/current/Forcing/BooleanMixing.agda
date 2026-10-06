{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.BooleanMixing {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Names 𝒮 using ( Name; Support )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; CodedComplete; _≤ᴮ_; ≤ᴮ-refl; ⊆ˢ-trans )
import Forcing.Mixing
import Forcing.FormulaBooleanCongruence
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

  private module Mixers = Forcing.Mixing.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  private module Atomics = Forcing.AtomicBoolean.WithOperations 𝒮 reflect realize extensional pairing separate unite power using ( module AtAlgebra )
  private module Formulas = Forcing.FormulaBooleanCongruence.WithOperations 𝒮 reflect realize extensional pairing separate unite power using ( module AtAlgebra )

  module AtAlgebra (lem : LEM ℓ) (B : S) (L : Lattice B)
    (Cm : Complement B L) (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    module Atomic = Atomics.AtAlgebra lem B L Cm Kc R reading using ( equality; name-equality-reading )
    private module Predicates = Forcing.BooleanPredicateClauses 𝒮 lem reflect realize extensional B L Cm Kc R reading using ( module Relation )
    module Mixing = Mixers.AtOrder B R (fst (Lattice.⊥ᴮ L)) Predicates.Relation.Order.order using ( module Equality; module OnSelection )
    module FormulaValues = Formulas.AtAlgebra lem B L Cm Kc R reading using ( module WithConstants )
    open Forcing.BooleanImplication 𝒮 extensional B L Cm

    module OnSelection (W : S) (supported : ⟨ Support B W ⟩) (φ : Formula S 2) where

      module Constructed = Mixing.OnSelection W supported φ
      open Constructed public using ( mixed; mixed-name; entry-reading; entry-origin; Selected )

      Compatible : Type ℓ
      Compatible = (p q : Pt B) (s t : S) → ⟨ s ∈ˢ W ⟩ → ⟨ t ∈ˢ W ⟩
        → ⟨ Selected s (fst p) ⟩ → ⟨ Selected t (fst q) ⟩
        → ⟨ (p ⊓ᴮ q) ≤ᴮ Atomic.equality s t ⟩

      private
        compatible-overlap : Compatible → Constructed.Overlap
        compatible-overlap compatible p q s t r hp hq hs ht left right below-left below-right = subst ⟨_⟩
          (Atomic.name-equality-reading s t ∣ W , hs , supported ∣₁ ∣ W , ht , supported ∣₁ point)
          (⊆ˢ-trans (⊓-glb (p , hp) (q , hq) point
            (Predicates.Relation.below-order point (p , hp) below-left)
            (Predicates.Relation.below-order point (q , hq) below-right))
            (compatible (p , hp) (q , hq) s t hs ht left right))
          where
          point : Pt B
          point = r , fst below-left

      mixed-equality-bound : Compatible → (p : Pt B) (s : S) → ⟨ s ∈ˢ W ⟩
        → ⟨ Selected s (fst p) ⟩ → ⟨ p ≤ᴮ Atomic.equality mixed s ⟩
      mixed-equality-bound compatible p s hs selected = subst ⟨_⟩
        (sym (Atomic.name-equality-reading mixed s mixed-name ∣ W , hs , supported ∣₁ p))
        (Constructed.mixed-equality (compatible-overlap compatible) (fst p) s (snd p) hs selected)

      module WithConstants {κ} (K : Type κ) (ι : K → S)
        (constants : (c : K) → ⟨ Name B (ι c) ⟩) where

        module Congruent = FormulaValues.WithConstants K ι constants using ( unary-substitution; module Values )
        open Congruent.Values using ( value )
        open Congruent.Values.Formulas using ( Named )

        branch-value-bound : Compatible → ∀ {n} (ψ : Formula K (suc n)) (γ : Vec S n)
          → Named γ → (p : Pt B) (s : S) → ⟨ s ∈ˢ W ⟩ → ⟨ Selected s (fst p) ⟩
          → ⟨ p ≤ᴮ value ψ (s ∷ γ) ⟩ → ⟨ p ≤ᴮ value ψ (mixed ∷ γ) ⟩
        branch-value-bound compatible ψ γ named p s hs selected forced = ⊆ˢ-trans
          (⊓-glb p (value ψ (s ∷ γ)) p (≤ᴮ-refl p) forced)
          (Congruent.unary-substitution ψ γ named p s mixed s-name mixed-name equality)
          where
          s-name : ⟨ Name B s ⟩
          s-name = ∣ W , hs , supported ∣₁

          equality : ⟨ p ≤ᴮ Atomic.equality s mixed ⟩
          equality = subst ⟨_⟩ (sym (Atomic.name-equality-reading s mixed s-name mixed-name p))
            (Mixing.Equality.symmetric (fst p) mixed s mixed-name s-name
              (Constructed.mixed-equality (compatible-overlap compatible) (fst p) s (snd p) hs selected))

module FromZFC (model : OrdinaryZFC) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional; hasPair; hasPower; hasSeparation; hasUnion )
  open WithOperations (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model)
    Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower public
