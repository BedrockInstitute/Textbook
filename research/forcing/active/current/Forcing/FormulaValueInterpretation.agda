{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.FormulaValueInterpretation {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; CodedComplete )
import Forcing.FormulaBoolean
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

  module AtAlgebra (lem : LEM ℓ) (B : S) (L : Lattice B) (Cm : Complement B L)
    (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    module WithConstants {κ} (K : Type κ) where

      Interpretation : Type (ℓ-max κ ℓ)
      Interpretation = Σ[ ι ∶ (K → S) ] ((c : K) → ⟨ Name B (ι c) ⟩)

      value : Interpretation → ∀ {n} → Formula K n → Vec S n → Pt B
      value (ι , constants) = Forcing.FormulaBoolean.WithOperations.AtAlgebra.WithConstants.value
        𝒮 reflect realize extensional pairing separate unite power lem B L Cm Kc R reading K ι constants

      abstract
        interpretation-agreement : (u v : Interpretation) → fst u ≡ fst v
          → ∀ {n} (φ : Formula K n) (γ : Vec S n) → value u φ γ ≡ value v φ γ
        interpretation-agreement u v same φ γ = cong (λ w → value w φ γ)
          (Σ≡Prop (λ ι → isPropΠ (λ c → ⟨ Name B (ι c) ⟩isProp)) {u = u} {v = v} same)

    private module Empty = WithConstants ⊥₀ using ( Interpretation; interpretation-agreement; value )

    abstract
      empty-interpretation-agreement : (u v : Empty.Interpretation)
        → ∀ {n} (φ : Formula ⊥₀ n) (γ : Vec S n) → Empty.value u φ γ ≡ Empty.value v φ γ
      empty-interpretation-agreement u v φ γ = Empty.interpretation-agreement u v (funExt (λ ())) φ γ

module FromZFC (model : OrdinaryZFC) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional; hasPair; hasPower; hasSeparation; hasUnion )
  open WithOperations (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model)
    Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower public
