{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.NameMapProperties {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf )
open import Forcing.Coding 𝒮 using ( Entry; KPair )
open import Forcing.EntryInduction 𝒮 using ( MembershipInduction )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.NameMapSyntax 𝒮
import Forcing.NameMapRecursion
import Forcing.PairProperties
import Forcing.OrdinaryOperations
import Forcing.OrdinaryInduction
import Forcing.AxiomSyntax
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

MappedEntry : S → S → S → S → Ω♯ (ℓ-suc ℓ)
MappedEntry K x s c = ∃̄[ a ∶ S ] ∃̄[ b ∶ S ] Entry a b x ∧̃ (Mapped K a s ∧̃ Entry b c K)

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (extensional : {s t : S} → ((p : S) → (p ∈ˢ s) ≡ (p ∈ˢ t)) → s ≡ t)
  (induction : MembershipInduction)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v)))) where

  private module Recursion = Forcing.NameMapRecursion.WithInduction 𝒮 reflect realize extensional induction using ( member-in; member-out )
  private module Equality = Forcing.PairProperties.WithEquality 𝒮 reflect realize using ( kPair-injective; module WithPairing )
  private module Pairing = Equality.WithPairing pairing using ( ordered; ordered-pair )

  abstract
    entry-out : (K x t s c : S) → ⟨ Mapped K x t ⟩♯ → ⟨ Entry s c t ⟩♯ → ⟨ MappedEntry K x s c ⟩♯
    entry-out K x t s c mapped = rec¬¬ (MappedEntry K x s c)
      (λ { (p , hp , pair) → rec¬¬ (MappedEntry K x s c)
        (λ { (a , labels) → rec¬¬ (MappedEntry K x s c)
          (λ { (b , hab , outputs) → rec¬¬ (MappedEntry K x s c)
            (λ { (d , had , coefficients) → rec¬¬ (MappedEntry K x s c)
              (λ { (e , hbe , pair′) → let equal = Equality.kPair-injective p s c d e pair pair′
                in ∣ a , ∣ b , hab , subst (λ v → ⟨ Mapped K a v ⟩♯) (sym (fst equal)) had ,
                  subst (λ v → ⟨ Entry b v K ⟩♯) (sym (snd equal)) hbe ∣¬¬ ∣¬¬ }) coefficients }) outputs }) labels })
        (Recursion.member-out K x t p mapped hp) })

    entry-in : (K x t s c : S) → ⟨ Mapped K x t ⟩♯ → ⟨ MappedEntry K x s c ⟩♯ → ⟨ Entry s c t ⟩♯
    entry-in K x t s c mapped = rec¬¬ (Entry s c t)
      (λ { (a , labels) → map¬¬ (λ { (b , hab , has , hbc) → Pairing.ordered s c ,
        Recursion.member-in K x t (Pairing.ordered s c) mapped
          ∣ a , ∣ b , hab , ∣ s , has , ∣ c , hbc , Pairing.ordered-pair s c ∣¬¬ ∣¬¬ ∣¬¬ ∣¬¬ ,
        Pairing.ordered-pair s c }) labels })

    entry-reading : (K x t s c : S) → ⟨ Mapped K x t ⟩♯ → Entry s c t ≡ MappedEntry K x s c
    entry-reading K x t s c mapped = Ω♯≡ (entry-out K x t s c mapped) (entry-in K x t s c mapped)

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( extensional; hasPair )
  private module Induction = Forcing.OrdinaryInduction.FromTheory 𝒮 reflect realize models describes using ( membership-induction )
  open WithOperations reflect realize Sets.extensional Induction.membership-induction Sets.hasPair public

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
