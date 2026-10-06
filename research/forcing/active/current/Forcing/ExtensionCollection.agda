{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.ExtensionCollection {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import FOL.Manipulation.Relabelling using ( ⊨-map )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import Forcing.AxiomSyntax using ( binaryUnderOne; binaryUnderTwo )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic )
open import Forcing.Collection 𝒮 using ( HasCollection )
open import Forcing.EntryInduction 𝒮 using ( MembershipInduction )
import Forcing.Collection
import Forcing.ExtensionFoundation
import Forcing.CollectionSchema
import FOL.Semantics
import FOL.Manipulation.Renaming

open hPropView 𝒮
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
  (induction : MembershipInduction) (collect : HasCollection) where

  private module Schemas = Forcing.CollectionSchema.WithOperations 𝒮 reflect realize pairing separate unite power collect using ( module AtOrder )
  private module Quotients = Forcing.ExtensionFoundation.WithOperations 𝒮 reflect realize pairing separate unite power induction using ( module AtGeneric )

  module AtGeneric (lem : LEM ℓ) (B R z : S) (order : ConditionOrder B R z)
    (U : S → hProp ℓ) (generic : Generic B R z U) where

    module Extension = Quotients.AtGeneric lem B R z order U generic
    open Extension public
      using ( ValidName; Carrier; value; membership; structure; extensional; point
            ; value-equality; value-membership; representative; value-entry-reading
            ; names; values; EnvVal; env-values; lift-environment; lift-formula; literal-truth
            ; hasSeparation; hasPower; hasEmpty; hasPair; hasUnion; hasFoundation; FoundationWitness
            ; source-value; emptyName; pairName; orderedName; ordered-name-value )
    private module Literals = FOL.Semantics.At structure Carrier id using ( _⊨_ )
    private module LiteralCollection = Forcing.Collection.WithConstants structure Carrier id using ( Collects )
    open Literals using () renaming ( _⊨_ to _⊨ᴸ_ )
    open Generic generic using ( inhabited )

    module WithConstants {κ} (K : Type κ) (ν : K → ValidName) where

      private module Inherited = Extension.WithConstants K ν
      open Inherited public
      open Model using () renaming ( _⊨_ to _⊨ᴺ_ )
      private module Collections = Forcing.Collection.WithConstants structure K (λ c → value (ν c)) using ( Collects; Total )
      private module Core = Schemas.AtOrder.WithConstants B R z order K (λ c → fst (ν c)) (λ c → snd (ν c)) using ( core; module AtFormula )
      private module Renaming = FOL.Manipulation.Renaming.Sat structure (λ c → value (ν c)) using ( ⊨-rename )

      private
        core-reading : (φ : Formula K 2) → ([] ⊨ᴺ Core.core φ) ≡
          (∀[ a ∶ Carrier ] Collections.Total φ a ⇒ (∃[ C ∶ Carrier ] Collections.Collects φ a C))
        core-reading φ = cong (λ P → ∀[ a ∶ Carrier ] P a)
          (funExt (λ a → cong₂ _⇒_
            (cong (λ P → ∀[ x ∶ Carrier ] membership x a ⇒ (∃[ y ∶ Carrier ] P x y))
              (funExt (λ x → funExt (λ y → Renaming.⊨-rename binaryUnderOne φ
                (y ∷ x ∷ a ∷ []) (y ∷ x ∷ []) (λ { zero → refl ; (suc zero) → refl })))))
            (cong (λ P → ∃[ C ∶ Carrier ] ∀[ x ∶ Carrier ] membership x a ⇒
              (∃[ y ∶ Carrier ] membership y C ⊓ P C x y))
              (funExt (λ C → funExt (λ x → funExt (λ y → Renaming.⊨-rename binaryUnderTwo φ
                (y ∷ x ∷ C ∷ a ∷ []) (y ∷ x ∷ []) (λ { zero → refl ; (suc zero) → refl }))))))))

        core-models : (φ : Formula K 2) → ⟨ [] ⊨ᴺ Core.core φ ⟩
        core-models φ = subst ⟨_⟩ (canonical-truth (Core.core φ) [])
          (map₁ (λ { (p , hp) → p , hp , Core.AtFormula.collection-forcing φ [] (λ ()) lem p }) inhabited)

      named-collection : (φ : Formula K 2) (t : ValidName) → ⟨ Collections.Total φ (value t) ⟩
        → ⟨ ∃[ C ∶ Carrier ] Collections.Collects φ (value t) C ⟩
      named-collection φ t = subst ⟨_⟩ (core-reading φ) (core-models φ) (value t)

    private module Named = WithConstants ValidName id using ( named-collection; module Model )
    private module NamedSemantics = Named.Model using ( _⊨_ )
    open NamedSemantics using () renaming ( _⊨_ to _⊨ᴰ_ )

    hasCollection : Forcing.Collection.HasCollection structure
    hasCollection A φ total = rec₁ squash₁
      (λ { (t , equal) → rec₁ squash₁ (assemble t equal) (lift-formula φ) }) (representative A)
      where
      assemble : (t : ValidName) → value t ≡ A
        → Σ[ ψ ∶ Formula ValidName 2 ] mapFo value ψ ≡ φ
        → ⟨ ∃[ C ∶ Carrier ] LiteralCollection.Collects φ A C ⟩
      assemble t equal (ψ , same) = map₁
        (λ { (C , collected) → C , λ x hx → map₁
          (λ { (y , hy , body) → y , hy , subst ⟨_⟩ (reading y x) body })
          (collected x (subst (λ D → ⟨ membership x D ⟩) (sym equal) hx)) })
        (Named.named-collection ψ t (λ x hx → map₁
          (λ { (y , body) → y , subst ⟨_⟩ (sym (reading y x)) body })
          (total x (subst (λ D → ⟨ membership x D ⟩) equal hx))))
        where
        reading : (y x : Carrier)
          → ((y ∷ x ∷ []) ⊨ᴰ ψ) ≡ ((y ∷ x ∷ []) ⊨ᴸ φ)
        reading y x = sym (⊨-map structure value id ψ (y ∷ x ∷ []))
          ∙ cong ((y ∷ x ∷ []) ⊨ᴸ_) same
