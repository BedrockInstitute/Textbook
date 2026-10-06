{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.ExtensionSeparation {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import FOL.Manipulation.Relabelling using ( ⊨-map )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Names 𝒮 using ( Support )
open import Forcing.Products 𝒮 using ( Product )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic; Truth )
open import Cubical.Foundations.Prelude using ( isPropIsContr )
open import Forcing.NameSeparations 𝒮 public using ( Source; sourceAt; sourceFormula; source-reading )
import Forcing.NameSeparations
import Forcing.NameConstruction
import Forcing.Names
import Forcing.Truth
import Forcing.Logic
import FOL.Semantics
import FOL.ZFModel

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
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Construction = Forcing.NameConstruction.WithOperations 𝒮 reflect realize pairing separate unite power using ( entry-reading )
  private module Roots = Forcing.NameSeparations.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtParameters )
  private module Names = Forcing.Names.WithEquality 𝒮 reflect realize using ( name-entry; support-entry )
  private module Quotients = Forcing.Truth.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtGeneric )

  module AtGeneric (lem : LEM ℓ) (B R z : S) (order : ConditionOrder B R z)
    (U : S → hProp ℓ) (generic : Generic B R z U) where

    module Extension = Quotients.AtGeneric lem B R z order U generic
    open Extension public
      using ( ValidName; Carrier; value; membership; structure; extensional; point
            ; value-equality; value-membership; representative; value-entry-reading
            ; names; values; EnvVal; env-values; lift-environment; lift-formula; literal-truth )
    private module Logic = Forcing.Logic.AtOrder 𝒮 B R z order using ( Regular; module AtGeneric )
    private module Evaluations = Logic.AtGeneric lem U generic separate using ( Evaluation )
    open import FOL.ZFModel structure using ( setOf-unique ) renaming ( SetOf to SetOfᴺ )
    private module Literals = FOL.Semantics.At structure Carrier id using ( _⊨_ )
    open Generic generic using ( proper; directed )

    private
      equal-environment : ∀ {n} (γ : Vec ValidName n) (η : Vec Carrier n) → EnvVal γ η
        → (d : ValidName) (x : Carrier) → value d ≡ x → EnvVal (d ∷ γ) (x ∷ η)
      equal-environment γ η h d x equal zero = equal
      equal-environment γ η h d x equal (suc i) = h i

    source-value : (t d : ValidName) (p : S) → ⟨ U p ⟩
      → ⟨ Source B R z (fst t) (fst d) p ⟩ → ⟨ membership (value d) (value t) ⟩
    source-value t d p hp = rec₁ ⟨ membership (value d) (value t) ⟩isProp
      (λ { (b , entry , below) → subst ⟨_⟩ (sym (value-entry-reading t (value d)))
        ∣ d , ∣ b , entry , Extension.Extension.accepted-above p b hp
          (snd (Names.name-entry B (fst t) (fst d) b (snd t) entry)) (snd (snd below)) , refl ∣₁ ∣₁ })

    module WithConstants {κ} (K : Type κ) (ν : K → ValidName) where

      module Formulas = Extension.WithConstants K ν using ( canonical-truth; forcing-truth; formula-eval; termName; module Compiled; module Model )
      open Formulas public using ( termName; formula-eval; forcing-truth; canonical-truth )
      module Compiled = Formulas.Compiled
      module Model = Formulas.Model using ( _⊨_ )

      private module SeparationNames = Roots.AtParameters.WithConstants B R z K (λ c → fst (ν c)) using ( separation-reading; separation-root-bound; separation-root-name; separationFormula; separationRoot )

      private
        separationFormula : ∀ {n} → ValidName → Formula K (suc n) → Vec ValidName n → Formula S 2
        separationFormula t φ γ = SeparationNames.separationFormula (fst t) φ (names γ)

        separation-reading : ∀ {n} (t : ValidName) (φ : Formula K (suc n))
          (γ : Vec ValidName n) (a p : S)
          → ((p ∷ a ∷ []) ⊨ separationFormula t φ γ)
            ≡ (Source B R z (fst t) a p ⊓ Formulas.Compiled.Forces φ (a ∷ names γ) p)
        separation-reading t φ γ = SeparationNames.separation-reading (fst t) φ (names γ)

      separationName : ∀ {n} (φ : Formula K (suc n)) (γ : Vec ValidName n)
        (t : ValidName) (A : S) → ⟨ Support B A ⟩ → ValidName
      separationName φ γ t A supported = SeparationNames.separationRoot A (fst t) φ (names γ) ,
        SeparationNames.separation-root-name A (fst t) φ (names γ) supported

      separation-name-bound : ∀ {n} (φ : Formula K (suc n)) (γ : Vec ValidName n)
        (t : ValidName) (A : S) (supported : ⟨ Support B A ⟩) (q : S)
        → ⟨ q ∈ˢ fst (separationName φ γ t A supported) ⟩ → ⟨ Product A B q ⟩
      separation-name-bound φ γ t A supported = SeparationNames.separation-root-bound A (fst t) φ (names γ)

      separation-name-source : ∀ {n} (φ : Formula K (suc n)) (γ : Vec ValidName n)
        (t : ValidName) (A : S) (supported : ⟨ Support B A ⟩) (a p : S)
        → ⟨ Entry a p (fst (separationName φ γ t A supported)) ⟩
        → ⟨ Source B R z (fst t) a p ⟩
      separation-name-source φ γ t A supported a p entry = fst
        (subst ⟨_⟩ (separation-reading t φ γ a p)
          (snd (snd (subst ⟨_⟩ (Construction.entry-reading A B (separationFormula t φ γ) a p) entry))))

      separation-name-reading : ∀ {n} (φ : Formula K (suc n))
        (γ : Vec ValidName n) (η : Vec Carrier n) → EnvVal γ η → (t : ValidName)
        → (A : S) → ⟨ fst t ∈ˢ A ⟩ → (supported : ⟨ Support B A ⟩) → (x : Carrier)
        → membership x (value (separationName φ γ t A supported))
          ≡ (membership x (value t) ⊓ Model._⊨_ (x ∷ η) φ)
      separation-name-reading φ γ η h t A htA supported x = ⇔toPath (forward x) (backward x)
        where
        Q : Carrier → hProp ℓ
        Q x = membership x (value t) ⊓ Model._⊨_ (x ∷ η) φ
        C = separationFormula t φ γ
        c : ValidName
        c = separationName φ γ t A supported

        truth : (d : ValidName) (x : Carrier) → value d ≡ x
          → Truth U (Formulas.Compiled.Forces φ (fst d ∷ names γ)) ≡ Model._⊨_ (x ∷ η) φ
        truth d x equal = Formulas.forcing-truth φ (d ∷ γ) (x ∷ η)
          (equal-environment γ η h d x equal)

        forward : (x : Carrier) → ⟨ membership x (value c) ⟩ → ⟨ Q x ⟩
        forward x member = rec₁ ⟨ Q x ⟩isProp
          (λ { (d , hb) → rec₁ ⟨ Q x ⟩isProp
            (λ { (b , entry , hb , equal) →
              let body = subst ⟨_⟩ (separation-reading t φ γ (fst d) b)
                    (snd (snd (subst ⟨_⟩ (Construction.entry-reading A B C (fst d) b) entry)))
              in subst (λ v → ⟨ membership v (value t) ⟩) equal (source-value t d b hb (fst body)) ,
                subst ⟨_⟩ (truth d x equal) ∣ b , hb , snd body ∣₁ }) hb })
          (subst ⟨_⟩ (value-entry-reading c x) member)

        backward : (x : Carrier) → ⟨ Q x ⟩ → ⟨ membership x (value c) ⟩
        backward x (member , body) = rec₁ ⟨ membership x (value c) ⟩isProp
          (λ { (d , ha) → rec₁ ⟨ membership x (value c) ⟩isProp
            (λ { (a , entry , ha , equal) → rec₁ ⟨ membership x (value c) ⟩isProp
              (λ { (p , hp , forced) → rec₁ ⟨ membership x (value c) ⟩isProp
                (λ { (b , hb , hba , hbp) →
                  let child = fst (Names.support-entry B A (fst t) (fst d) a supported htA entry)
                      regular = Evaluations.Evaluation.regular
                        (Formulas.formula-eval φ (d ∷ γ) (x ∷ η)
                          (equal-environment γ η h d x equal))
                      force-b = Logic.Regular.lower regular p b (fst (proper p hp)) hbp forced
                      new-entry = subst ⟨_⟩ (sym (Construction.entry-reading A B C (fst d) b))
                        (child , fst (proper b hb) , subst ⟨_⟩
                          (sym (separation-reading t φ γ (fst d) b)) (∣ a , entry , hba ∣₁ , force-b))
                  in subst ⟨_⟩ (sym (value-entry-reading c x))
                    ∣ d , ∣ b , new-entry , hb , equal ∣₁ ∣₁ }) (directed a p ha hp) })
              (subst ⟨_⟩ (sym (truth d x equal)) body) }) ha })
          (subst ⟨_⟩ (value-entry-reading t x) member)


      named-separation : ∀ {n} (φ : Formula K (suc n))
        (γ : Vec ValidName n) (η : Vec Carrier n) → EnvVal γ η → (t : ValidName)
        → isContr (SetOfᴺ (λ x → membership x (value t) ⊓ Model._⊨_ (x ∷ η) φ))
      named-separation φ γ η h t = rec₁ isPropIsContr
        (λ { (A , htA , supported) → setOf-unique (λ {x} {y} → extensional x y) Q
          (value (separationName φ γ t A supported) ,
            separation-name-reading φ γ η h t A htA supported) }) (snd t)
        where
        Q : Carrier → hProp ℓ
        Q x = membership x (value t) ⊓ Model._⊨_ (x ∷ η) φ

    private module Named = WithConstants ValidName id using ( named-separation )

    hasSeparation : (a : Carrier) (φ : Formula Carrier 1)
      → isContr (SetOfᴺ (λ x → membership x a ⊓ Literals._⊨_ (x ∷ []) φ))
    hasSeparation a φ = rec₁ isPropIsContr
      (λ { (t , equal) → rec₁ isPropIsContr
        (λ { (ψ , formula-path) → subst
          (λ b → isContr (SetOfᴺ (λ x → membership x b ⊓ Literals._⊨_ (x ∷ []) φ))) equal
          (subst (λ Q → isContr (SetOfᴺ Q))
            (funExt (λ x → cong (membership x (value t) ⊓_)
              (sym (⊨-map structure value id ψ (x ∷ []))
                ∙ cong (Literals._⊨_ (x ∷ [])) formula-path)))
            (Named.named-separation ψ [] [] (env-values []) t)) }) (lift-formula φ) }) (representative a)
