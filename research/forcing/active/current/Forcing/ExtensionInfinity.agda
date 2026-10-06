{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.ExtensionInfinity {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.CheckSyntax 𝒮 using ( Check )
open import Forcing.Infinity 𝒮 using ( HasInfinity )
open import Forcing.AxiomSyntax using ( infinitySentence )
open import Forcing.EntryInduction 𝒮 using ( MembershipInduction )
open import Forcing.Collection 𝒮 using ( HasCollection )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic )
import Forcing.InfinityForcing
import Forcing.CheckProperties
import Forcing.ExtensionCollection
import Forcing.Infinity

import Forcing.FormulaCode

open hPropView 𝒮
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (ground-extensional : {s t : S} → ((p : S) → (p ∈ˢ s) ≡ (p ∈ˢ t)) → s ≡ t)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
  (induction : MembershipInduction) (collect : HasCollection) (infinity : HasInfinity) where

  private module Forces = Forcing.InfinityForcing.WithOperations 𝒮 reflect realize ground-extensional pairing separate unite power induction collect infinity using ( module AtOrder )
  private module Properties = Forcing.CheckProperties.WithOperations 𝒮 reflect realize ground-extensional induction pairing using ( entry-in; entry-out )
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
    private module Model = hPropView structure using ( _≈ˢ_ )
    private module Infinity = Forcing.Infinity structure using ( HasInfinity )
    open Generic generic using ( proper; inhabited )

    CheckedValue : S → S → Carrier → hProp ℓ
    CheckedValue b x v = ∃[ t ∶ ValidName ] Check b x (fst t) ⊓ Model._≈ˢ_ (value t) v

    checked-membership : (b : S) → ⟨ U b ⟩ → (x : S) (t : ValidName) → ⟨ Check b x (fst t) ⟩
      → (v : Carrier) → membership v (value t) ≡ (∃[ y ∶ S ] (y ∈ˢ x) ⊓ CheckedValue b y v)
    checked-membership b hb x t checked v = ⇔toPath forward backward
      where
      target = ∃[ y ∶ S ] (y ∈ˢ x) ⊓ CheckedValue b y v

      forward : ⟨ membership v (value t) ⟩ → ⟨ target ⟩
      forward member = rec₁ ⟨ target ⟩isProp (λ { (s , entries) → rec₁ ⟨ target ⟩isProp
        (λ { (c , entry , hc , equal) → map₁ (λ { (y , hy , child) → y , hy , ∣ s , child , equal ∣₁ })
          (snd (Properties.entry-out b x (fst t) (fst s) c checked entry)) }) entries })
        (subst ⟨_⟩ (value-entry-reading t v) member)

      backward : ⟨ target ⟩ → ⟨ membership v (value t) ⟩
      backward = rec₁ ⟨ membership v (value t) ⟩isProp (λ { (y , hy , valueY) →
        subst ⟨_⟩ (sym (value-entry-reading t v))
          (map₁ (λ { (s , child , equal) → s , ∣ b , Properties.entry-in b x (fst t) (fst s) b checked
            (realize b b refl , ∣ y , hy , child ∣₁) , hb , equal ∣₁ }) valueY) })

    private module Codes = Forcing.FormulaCode.Parameters 𝒮 B R z using ( empty-constants )
    private module Pure = Extension.WithConstants ⊥₀ ⊥₀-rec using ( canonical-truth )
    private module Forced = Forces.AtOrder B R z order using ( infinity-forcing )

    hasInfinity : Infinity.HasInfinity
    hasInfinity = subst ⟨_⟩ (Pure.canonical-truth infinitySentence [])
      (map₁ (λ { (p , hp) → p , hp , subst ⟨_⟩ (Codes.empty-constants ⊥₀-rec (λ c → fst (⊥₀-rec c)) infinitySentence [] p) (Forced.infinity-forcing lem p) }) inhabited)
