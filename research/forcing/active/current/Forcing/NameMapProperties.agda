{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.NameMapProperties {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.ZFModel 𝒮 using ( SetOf )
open import Forcing.Coding 𝒮 using ( Entry; KPair )
open import Forcing.EntryInduction 𝒮 using ( MembershipInduction )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.NameMapSyntax 𝒮
import Forcing.NameMapRecursion
import Forcing.PairProperties
import Forcing.OrdinaryOperations
import Forcing.OrdinaryInduction
import Forcing.AxiomSyntax

open hPropView 𝒮

MappedEntry : S → S → S → S → hProp ℓ
MappedEntry K x s c = ∃[ a ∶ S ] ∃[ b ∶ S ] Entry a b x ⊓ (Mapped K a s ⊓ Entry b c K)

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (extensional : {s t : S} → ((p : S) → (p ∈ˢ s) ≡ (p ∈ˢ t)) → s ≡ t)
  (induction : MembershipInduction)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v)))) where

  private module Recursion = Forcing.NameMapRecursion.WithInduction 𝒮 reflect realize extensional induction using ( member-in; member-out )
  private module Equality = Forcing.PairProperties.WithEquality 𝒮 reflect realize using ( kPair-injective; module WithPairing )
  private module Pairing = Equality.WithPairing pairing using ( ordered; ordered-pair )

  abstract
    entry-out : (K x t s c : S) → ⟨ Mapped K x t ⟩ → ⟨ Entry s c t ⟩ → ⟨ MappedEntry K x s c ⟩
    entry-out K x t s c mapped = rec₁ ⟨ MappedEntry K x s c ⟩isProp
      (λ { (p , hp , pair) → rec₁ ⟨ MappedEntry K x s c ⟩isProp
        (λ { (a , labels) → rec₁ ⟨ MappedEntry K x s c ⟩isProp
          (λ { (b , hab , outputs) → rec₁ ⟨ MappedEntry K x s c ⟩isProp
            (λ { (d , had , coefficients) → rec₁ ⟨ MappedEntry K x s c ⟩isProp
              (λ { (e , hbe , pair′) → let equal = Equality.kPair-injective p s c d e pair pair′
                in ∣ a , ∣ b , hab , subst (λ v → ⟨ Mapped K a v ⟩) (sym (fst equal)) had ,
                  subst (λ v → ⟨ Entry b v K ⟩) (sym (snd equal)) hbe ∣₁ ∣₁ }) coefficients }) outputs }) labels })
        (Recursion.member-out K x t p mapped hp) })

    entry-in : (K x t s c : S) → ⟨ Mapped K x t ⟩ → ⟨ MappedEntry K x s c ⟩ → ⟨ Entry s c t ⟩
    entry-in K x t s c mapped = rec₁ ⟨ Entry s c t ⟩isProp
      (λ { (a , labels) → map₁ (λ { (b , hab , has , hbc) → Pairing.ordered s c ,
        Recursion.member-in K x t (Pairing.ordered s c) mapped
          ∣ a , ∣ b , hab , ∣ s , has , ∣ c , hbc , Pairing.ordered-pair s c ∣₁ ∣₁ ∣₁ ∣₁ ,
        Pairing.ordered-pair s c }) labels })

    entry-reading : (K x t s c : S) → ⟨ Mapped K x t ⟩ → Entry s c t ≡ MappedEntry K x s c
    entry-reading K x t s c mapped = ⇔toPath (entry-out K x t s c mapped) (entry-in K x t s c mapped)

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (models : ModelsZF) (lem : LEM ℓ) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models using ( extensional; hasPair )
  private module Induction = Forcing.OrdinaryInduction.FromTheory 𝒮 reflect realize models lem using ( membership-induction )
  open WithOperations reflect realize Sets.extensional Induction.membership-induction Sets.hasPair public

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) lem public
