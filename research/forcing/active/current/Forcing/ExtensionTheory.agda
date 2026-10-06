{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.ExtensionTheory {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.EntryInduction 𝒮 using ( MembershipInduction )
open import Forcing.Collection 𝒮 using ( HasCollection )
open import Forcing.Infinity 𝒮 using ( HasInfinity )
open import Forcing.WellOrder 𝒮 using ( HasWellOrder )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic )
import FOL.ZFModel
import Forcing.ExtensionInfinity
import Forcing.ExtensionChoice
import Forcing.OrdinaryTheory

open hPropView 𝒮
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (ground-extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (pairing : (a b : S) → isContr (SetOf (λ x → (x ≈ˢ a) ⊔ (x ≈ˢ b))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
  (induction : MembershipInduction) (collect : HasCollection)
  (infinity : HasInfinity) (wellOrder : HasWellOrder) where

  private module Quotients = Forcing.ExtensionInfinity.WithOperations 𝒮 reflect realize ground-extensional pairing separate unite power induction collect infinity using ( module AtGeneric )
  private module Choices = Forcing.ExtensionChoice.WithOperations 𝒮 reflect realize pairing separate unite power induction collect wellOrder using ( module AtGeneric )

  module AtGeneric (lem : LEM ℓ) (B R z : S) (order : ConditionOrder B R z)
    (U : S → hProp ℓ) (generic : Generic B R z U) where

    open Quotients.AtGeneric lem B R z order U generic public
    open Choices.AtGeneric lem B R z order U generic public using ( hasChoice; hasUniqueChoice )
    module Theory = Forcing.OrdinaryTheory structure using ( ModelsZF; ModelsZFC; OrdinaryZFC; module FromOperations )
    private module Actual = Theory.FromOperations (λ x y equal → equal) (λ x y equal → equal) (λ {a} {b} agree → extensional a b agree) hasEmpty hasPair hasUnion hasPower hasSeparation hasCollection hasInfinity hasFoundation using ( modelsZF; modelsZFC; ordinaryZFC )

    modelsZF : Theory.ModelsZF
    modelsZF = Actual.modelsZF

    modelsZFC : Theory.ModelsZFC
    modelsZFC = Actual.modelsZFC hasChoice

    ordinaryZFC : Theory.OrdinaryZFC
    ordinaryZFC = Actual.ordinaryZFC (FOL.ZFModel.℩ structure hasEmpty) hasChoice
