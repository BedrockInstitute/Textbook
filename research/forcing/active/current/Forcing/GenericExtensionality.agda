{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.GenericExtensionality {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce )
open import Forcing.AtomicWitness 𝒮
  using ( Witness; Bad; defined-witness; defined-counterexample )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Definability 𝒮 using ( defined-equality )
open import Forcing.Generic 𝒮 using ( Positive; Generic; Truth )
open import Cubical.HITs.SetQuotients.Base using ( squash/ )
import Forcing.AtomicWitness
import Forcing.Definability
import Forcing.GenericQuotient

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

  private module Quotients = Forcing.GenericQuotient.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtGeneric; module Names )
  private module Witnesses = Forcing.AtomicWitness.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )

  module AtGeneric (lem : LEM ℓ) (B R z : S) (order : ConditionOrder B R z)
    (U : S → hProp ℓ) (generic : Generic B R z U) where

    private module Quotient = Quotients.AtGeneric B R z order U generic using ( ValidName; NameEquality; NameMembership; Carrier; value; membership; structure; value-equality; value-membership; representative; point; module Equality )
    private module Atomic = Witnesses.AtOrder B R z order using ( witness-membership; membership-density; witness-lower; negative-bad-dense; module Conditions )
    private module Defined = Forcing.Definability.AtOrder 𝒮 B R z order using ( module WithSeparation )
    private module Separated = Defined.WithSeparation separate using ( module AtGeneric )
    private module Decisions = Separated.AtGeneric lem U generic using ( generic-pick; generic-negative; generic-decide )
    open Quotient public
      using ( ValidName; Carrier; value; membership; structure; value-equality
            ; value-membership; representative; point )
    open Generic generic using ( proper; upward )
    open ConditionOrder order using ( reflexive; zero-only )

    positive-above : (p b : S) → ⟨ U p ⟩ → ⟨ b ∈ˢ B ⟩ → ⟨ Entry p b R ⟩
      → ⟨ Positive B z b ⟩
    positive-above p b hp hb hpb = hb , λ h → snd (proper p hp)
      (zero-only p (fst (proper p hp))
        (subst (λ c → ⟨ Entry p c R ⟩) (reflect b z h) hpb))

    accepted-above : (p b : S) → ⟨ U p ⟩ → ⟨ b ∈ˢ B ⟩ → ⟨ Entry p b R ⟩ → ⟨ U b ⟩
    accepted-above p b hp hb hpb = upward p b hp (positive-above p b hp hb hpb) hpb

    witness-truth : (k : Bool) (s t : ValidName)
      → Truth U (λ p → Witness k B R z p (fst s) (fst t)) ≡ Quotient.NameMembership s t
    witness-truth k s t = ⇔toPath
      (map₁ (λ { (p , hp , hW) → p , hp , Atomic.witness-membership k (fst s) (fst t) p
        (snd s) (snd t) (fst (proper p hp)) hW }))
      (rec₁ ⟨ Truth U (λ p → Witness k B R z p (fst s) (fst t)) ⟩isProp
        (λ { (p , hp , hm) → Decisions.generic-pick
          (λ q → Witness k B R z q (fst s) (fst t))
          (defined-witness k B R z (fst s) (fst t)) p hp
          (Atomic.membership-density k (fst s) (fst t) p (snd s) (snd t) hm) }))

    member-entry : (d t : ValidName) (b : S) → ⟨ Entry (fst d) b (fst t) ⟩ → ⟨ U b ⟩
      → ⟨ membership (value d) (value t) ⟩
    member-entry d t b entry hb = ∣ b , hb , Quotient.Equality.membership-entry b
      (fst d) (fst t) b (fst (proper b hb)) (snd d) (fst (proper b hb)) entry
      (reflexive b (fst (proper b hb))) ∣₁

    EntryValue : ValidName → Carrier → hProp ℓ
    EntryValue t x = ∃[ d ∶ ValidName ] ∃[ b ∶ S ]
      Entry (fst d) b (fst t) ⊓ (U b ⊓ ((value d ≡ x) , squash/ (value d) x))

    value-entry-reading : (t : ValidName) (x : Carrier)
      → membership x (value t) ≡ EntryValue t x
    value-entry-reading t x = ⇔toPath forward backward
      where
      forward : ⟨ membership x (value t) ⟩ → ⟨ EntryValue t x ⟩
      forward member = rec₁ ⟨ EntryValue t x ⟩isProp
        (λ { (s , hsx) → rec₁ ⟨ EntryValue t x ⟩isProp
          (λ { (p , hp , hW) → rec₁ ⟨ EntryValue t x ⟩isProp
            (λ { (a , hb) → map₁ (λ { (b , entry , hpb , he) →
              let info = Quotients.Names.name-entry B (fst t) a b (snd t) entry
                  d = a , fst info
                  equal = subst ⟨_⟩ (sym (value-equality s d)) ∣ p , hp , he ∣₁
              in d , ∣ b , entry , accepted-above p b hp (snd info) hpb , sym equal ∙ hsx ∣₁ }) hb }) hW })
          (subst ⟨_⟩ (sym (witness-truth false s t))
            (subst (λ v → ⟨ membership v (value t) ⟩) (sym hsx) member)) }) (representative x)

      backward : ⟨ EntryValue t x ⟩ → ⟨ membership x (value t) ⟩
      backward = rec₁ ⟨ membership x (value t) ⟩isProp
        (λ { (d , hb) → rec₁ ⟨ membership x (value t) ⟩isProp
          (λ { (b , entry , hb , equal) → subst (λ v → ⟨ membership v (value t) ⟩)
            equal (member-entry d t b entry hb) }) hb })

    private
      no-witness : (k : Bool) (s t : ValidName) (p : S) → ⟨ U p ⟩
        → ⟨ Atomic.Conditions.Neg (λ q → Witness k B R z q (fst s) (fst t)) p ⟩
        → ⟨ Truth U (λ q → Witness k B R z q (fst s) (fst t)) ⟩ → ⟨ ⊥ {ℓ} ⟩
      no-witness k s t p hp negative = subst ⟨_⟩
        (Decisions.generic-negative (λ q → Witness k B R z q (fst s) (fst t))
          (defined-witness k B R z (fst s) (fst t))
          (Atomic.witness-lower k (fst s) (fst t) (snd s) (snd t))) ∣ p , hp , negative ∣₁

      reject-bad : (k : Bool) (s t : ValidName)
        → ((d : ValidName) → ⟨ membership (value d) (value s) ⟩ → ⟨ membership (value d) (value t) ⟩)
        → (p : S) → ⟨ U p ⟩ → ⟨ Bad k B R z p (fst s) (fst t) ⟩ → ⟨ ⊥ {ℓ} ⟩
      reject-bad k s t transfer p hp = rec₁ ⟨ ⊥ {ℓ} ⟩isProp
        (λ { (a , hb) → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
          (λ { (b , entry , hpb , negative) →
            let info = Quotients.Names.name-entry B (fst s) a b (snd s) entry
                d = a , fst info
                member = member-entry d s b entry (accepted-above p b hp (snd info) hpb)
            in no-witness k d t p hp negative
              (subst ⟨_⟩ (sym (witness-truth k d t)) (transfer d member)) }) hb })

    value-extensional : (s t : ValidName)
      → ((x : Carrier) → membership x (value s) ≡ membership x (value t))
      → value s ≡ value t
    value-extensional s t same = rec₁ (squash/ (value s) (value t))
      (λ { (inl forced) → subst ⟨_⟩ (sym (value-equality s t)) forced
         ; (inr negative) → from-negative negative })
      (Decisions.generic-decide (λ p → EqForce B R z p (fst s) (fst t))
        (defined-equality B R z (fst s) (fst t)))
      where
      reject : (p : S) → ⟨ U p ⟩
        → ⟨ Bad false B R z p (fst s) (fst t) ⊔ Bad true B R z p (fst t) (fst s) ⟩
        → ⟨ ⊥ {ℓ} ⟩
      reject p hp = rec₁ ⟨ ⊥ {ℓ} ⟩isProp
        (λ { (inl bad) → reject-bad false s t (λ d → subst ⟨_⟩ (same (value d))) p hp bad
           ; (inr bad) → reject-bad true t s (λ d → subst ⟨_⟩ (sym (same (value d)))) p hp bad })

      from-negative : ⟨ Truth U (Atomic.Conditions.Neg (λ q → EqForce B R z q (fst s) (fst t))) ⟩
        → value s ≡ value t
      from-negative = rec₁ (squash/ (value s) (value t))
        (λ { (p , hp , negative) → rec₁ (squash/ (value s) (value t))
          (λ { (q , hq , bad) → ⊥*-rec (reject q hq bad) })
          (Decisions.generic-pick
            (λ q → Bad false B R z q (fst s) (fst t) ⊔ Bad true B R z q (fst t) (fst s))
            (defined-counterexample B R z (fst s) (fst t)) p hp
            (Atomic.negative-bad-dense lem (fst s) (fst t) p (snd s) (snd t) negative)) })

    extensional : (x y : Carrier) → ((v : Carrier) → membership v x ≡ membership v y) → x ≡ y
    extensional x y same = rec₁ (squash/ x y)
      (λ { (s , hsx) → rec₁ (squash/ x y)
        (λ { (t , hty) → sym hsx ∙ value-extensional s t
          (λ v → cong (membership v) hsx ∙ same v ∙ sym (cong (membership v) hty)) ∙ hty })
        (representative y) }) (representative x)
