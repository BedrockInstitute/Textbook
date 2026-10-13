{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.SeparationForcing {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce; MemForce )
open import Forcing.AtomicLocality 𝒮 using ( EqWitness )
open import Forcing.Names 𝒮 using ( Name; Support )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.NameSeparations 𝒮 using ( Source )
import Forcing.NameSeparations
import Forcing.Names
import Forcing.ConditionOrder
import Forcing.AtomicEquivalence
import Forcing.FormulaRegularity
import Forcing.FormulaCongruence
import Forcing.Logic
open import Forcing.Stable using ( _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Roots = Forcing.NameSeparations.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtParameters )
  private module Names = Forcing.Names.WithEquality 𝒮 reflect realize using ( name-entry; support-entry )
  private module Equivalence = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  private module Regularity = Forcing.FormulaRegularity.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  private module Congruences = Forcing.FormulaCongruence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; below-refl; below-trans )
    private module Atomic = Equivalence.AtOrder B R z order using ( membership-entry; membership-left; reflexive; symmetric; module Regularity )
    private module Logic = Forcing.Logic.AtOrder 𝒮 B R z order using ( Regular )

    private
      source-member : (t a p q : S) → ⟨ Name B t ⟩♯ → ⟨ q ∈ˢ B ⟩♯ → ⟨ Entry q p R ⟩♯
        → ⟨ Source B R z t a p ⟩♯ → ⟨ Name B a ∧̃ MemForce B R z q a t ⟩♯
      source-member t a p q ht hq hqp = rec¬¬ (Name B a ∧̃ MemForce B R z q a t)
        (λ { (b , entry , below) →
          let info = Names.name-entry B t a b ht entry
          in fst info , Atomic.membership-entry q a t b hq (fst info) (snd info) entry
            (ConditionOrder.transitive order q p b hq (fst below) (snd info) hqp (snd (snd below))) })

    module WithConstants {κ} (K : Type κ) (ι : K → S)
      (constants : (c : K) → ⟨ Name B (ι c) ⟩♯) where

      module Separation = Roots.AtParameters.WithConstants B R z K ι using ( separation-root-bound; separation-root-entry; separation-root-name; separationRoot )
      module Formulas = Regularity.AtOrder.WithConstants B R z order K ι constants using ( Named; regular; module Compiled )
      private module Congruence = Congruences.AtOrder.WithConstants B R z order K ι constants using ( Equated; forces-congr-below )
      open Formulas using ( Named )
      open Formulas.Compiled using ( Forces )
      open Separation using ( separationRoot )

      private
        push-named : ∀ {n} (γ : Vec S n) → Named γ → (x : S) → ⟨ Name B x ⟩♯ → Named (x ∷ γ)
        push-named γ named x hx zero = hx
        push-named γ named x hx (suc i) = named i

        body-congr : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) → Named γ
          → (p x a : S) → ⟨ Positive B z p ⟩♯ → ⟨ Name B x ⟩♯ → ⟨ Name B a ⟩♯
          → ⟨ EqForce B R z p x a ⟩♯ → Forces φ (x ∷ γ) p ≡ Forces φ (a ∷ γ) p
        body-congr φ γ named p x a positive hx ha equal =
          Congruence.forces-congr-below φ (x ∷ γ) (a ∷ γ)
            (push-named γ named x hx) (push-named γ named a ha) p (fst positive)
            same p (Conditions.below-refl p (fst positive) (snd positive))
          where
          same : Congruence.Equated p (x ∷ γ) (a ∷ γ)
          same zero = equal
          same (suc i) = Atomic.reflexive p (lookup i γ) (fst positive) (named i)

        member-density : ∀ {n} (A t : S) (φ : Formula K (suc n)) (γ : Vec S n) → Named γ
          → (p x : S) → ⟨ Name B x ⟩♯ → ⟨ Name B t ⟩♯
          → ⟨ MemForce B R z p x (separationRoot A t φ γ) ⟩♯
          → ⟨ Conditions.Dense (λ r → MemForce B R z r x t ∧̃ Forces φ (x ∷ γ) r) p ⟩♯
        member-density A t φ γ named p x hx ht member q hq = rec¬¬ target
          (λ { (r , children) → rec¬¬ target
            (λ { (a , weights) → map¬¬
              (λ { (b , hr , entry , hrb , equal) → r , hr , follow r a b hr entry hrb equal }) weights }) children })
          (snd member q hq)
          where
          root = separationRoot A t φ γ
          target : Ω♯ (ℓ-suc ℓ)
          target = ∃̄[ r ∶ S ] Below B R z r q ∧̃ (MemForce B R z r x t ∧̃ Forces φ (x ∷ γ) r)

          follow : (r a b : S) → ⟨ Below B R z r q ⟩♯ → ⟨ Entry a b root ⟩♯
            → ⟨ Entry r b R ⟩♯ → ⟨ EqForce B R z r x a ⟩♯
            → ⟨ MemForce B R z r x t ∧̃ Forces φ (x ∷ γ) r ⟩♯
          follow r a b hr entry hrb equal =
            Atomic.membership-left r a x t ha hx ht (Atomic.symmetric r x a hx ha equal) (snd source) ,
            subst ⟨_⟩♯ (sym (body-congr φ γ named r x a positive hx ha equal)) forced
            where
            reading = subst ⟨_⟩♯ (Separation.separation-root-entry A t φ γ a b) entry
            source = source-member t a b r ht (fst hr) hrb (fst (snd (snd reading)))
            ha = fst source
            positive : ⟨ Positive B z r ⟩♯
            positive = fst hr , fst (snd hr)
            forced : ⟨ Forces φ (a ∷ γ) r ⟩♯
            forced = Logic.Regular.lower (Formulas.regular φ (a ∷ γ) (push-named γ named a ha))
              b r (fst (snd reading)) (fst hr , fst (snd hr) , hrb) (snd (snd (snd reading)))

        member-intro : ∀ {n} (A t : S) (φ : Formula K (suc n)) (γ : Vec S n) → Named γ
          → ⟨ Support B A ⟩♯ → ⟨ t ∈ˢ A ⟩♯ → (p x : S)
          → ⟨ Name B x ⟩♯ → ⟨ Name B t ⟩♯
          → ⟨ MemForce B R z p x t ⟩♯ → ⟨ Forces φ (x ∷ γ) p ⟩♯
          → ⟨ MemForce B R z p x (separationRoot A t φ γ) ⟩♯
        member-intro A t φ γ named supported htA p x hx ht member body = fst member , λ q hq →
          rec¬¬ (EqWitness false B R z q x root)
            (λ { (r , children) → rec¬¬ (EqWitness false B R z q x root)
              (λ { (a , weights) → map¬¬
                (λ { (b , hr , entry , hrb , equal) → r , ∣ a , ∣ r , hr ,
                  new-entry q hq r a b hr entry hrb equal ,
                  ConditionOrder.reflexive order r (fst hr) , equal ∣¬¬ ∣¬¬ }) weights }) children })
            (snd member q hq)
          where
          root = separationRoot A t φ γ

          new-entry : (q : S) → ⟨ Below B R z q p ⟩♯ → (r a b : S)
            → ⟨ Below B R z r q ⟩♯ → ⟨ Entry a b t ⟩♯ → ⟨ Entry r b R ⟩♯
            → ⟨ EqForce B R z r x a ⟩♯ → ⟨ Entry a r root ⟩♯
          new-entry q hq r a b hr entry hrb equal = subst ⟨_⟩♯
            (sym (Separation.separation-root-entry A t φ γ a r))
            (fst (Names.support-entry B A t a b supported htA entry) , fst hr ,
              ∣ b , entry , fst hr , fst (snd hr) , hrb ∣¬¬ ,
              subst ⟨_⟩♯ (body-congr φ γ named r x a (fst hr , fst (snd hr)) hx ha equal) forced)
            where
            ha : ⟨ Name B a ⟩♯
            ha = fst (Names.name-entry B t a b ht entry)
            forced : ⟨ Forces φ (x ∷ γ) r ⟩♯
            forced = Logic.Regular.lower (Formulas.regular φ (x ∷ γ) (push-named γ named x hx))
              p r (fst member) (Conditions.below-trans p q r (fst member) hr hq) body

      abstract
        separation-member : ∀ {n} (A t : S) (φ : Formula K (suc n)) (γ : Vec S n) → Named γ
          → ⟨ Support B A ⟩♯ → ⟨ t ∈ˢ A ⟩♯ → (p x : S) → ⟨ Positive B z p ⟩♯
          → ⟨ Name B x ⟩♯ → ⟨ Name B t ⟩♯
          → MemForce B R z p x (separationRoot A t φ γ)
            ≡ (MemForce B R z p x t ∧̃ Forces φ (x ∷ γ) p)
        separation-member A t φ γ named supported htA p x positive hx ht = Ω♯≡ forward
          (λ { (member , body) → member-intro A t φ γ named supported htA p x hx ht member body })
          where
          forward : ⟨ MemForce B R z p x (separationRoot A t φ γ) ⟩♯
            → ⟨ MemForce B R z p x t ∧̃ Forces φ (x ∷ γ) p ⟩♯
          forward member = Atomic.Regularity.membership-dense x t p (fst positive)
            (λ q hq → map¬¬ (λ { (r , hr , pair) → r , hr , fst pair }) (dense q hq)) ,
            Logic.Regular.closed (Formulas.regular φ (x ∷ γ) (push-named γ named x hx)) p positive
              (λ q hq → map¬¬ (λ { (r , hr , pair) → r , hr , snd pair }) (dense q hq))
            where
            dense : ⟨ Conditions.Dense (λ r → MemForce B R z r x t ∧̃ Forces φ (x ∷ γ) r) p ⟩♯
            dense = member-density A t φ γ named p x hx ht member
