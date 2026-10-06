{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.ExtensionChoice {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.WellOrder 𝒮 using ( HasWellOrder )
open import Forcing.Collection 𝒮 using ( HasCollection )
open import Forcing.EntryInduction 𝒮 using ( MembershipInduction )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic )
import Forcing.ExtensionCollection
import Forcing.Choice
import Forcing.ChoiceSchema

open hPropView 𝒮
open At S id using ( _⊨_ )

open import Forcing.NameChoices 𝒮 public using ( Selection; selectionFormula; selection-reading )
open import Cubical.Data.Empty using () renaming ( elim to ⊥₀-elim )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
  (induction : MembershipInduction) (collect : HasCollection) (well-order : HasWellOrder) where

  private module Schemas = Forcing.ChoiceSchema.WithOperations 𝒮 reflect realize pairing separate unite power well-order
  private module Quotients = Forcing.ExtensionCollection.WithOperations 𝒮 reflect realize pairing separate unite power induction collect using ( module AtGeneric )

  module AtGeneric (lem : LEM ℓ) (B R z : S) (order : ConditionOrder B R z)
    (U : S → hProp ℓ) (generic : Generic B R z U) where

    module Extension = Quotients.AtGeneric lem B R z order U generic
    open Extension public
      using ( ValidName; Carrier; value; membership; structure; extensional; point
            ; value-equality; value-membership; representative; value-entry-reading
            ; names; values; EnvVal; env-values; lift-environment; lift-formula; literal-truth
            ; hasSeparation; hasPower; hasEmpty; hasPair; hasUnion; hasFoundation; FoundationWitness
            ; hasCollection; source-value; emptyName; pairName; orderedName; ordered-name-value )
    module WithConstants {κ} (K : Type κ) (ν : K → ValidName) = Extension.WithConstants K ν
    private module Choice = Forcing.Choice structure
    private module UniqueChoice = Choice.WithEquality (λ x y equal → equal)
    private module Pure = Extension.WithConstants ⊥₀ ⊥₀-rec
    private module Forced = Schemas.AtOrder.WithConstants B R z order ⊥₀ ⊥₀-rec ⊥₀-elim
    open Generic generic using ( inhabited )

    hasChoice : Choice.HasChoice
    hasChoice = subst ⟨_⟩ (Pure.canonical-truth Choice.choiceSentence [])
      (map₁ (λ { (p , hp) → p , hp , Forced.choice-forcing lem p }) inhabited)

    hasUniqueChoice : UniqueChoice.HasUniqueChoice
    hasUniqueChoice = UniqueChoice.unique-choice hasChoice
