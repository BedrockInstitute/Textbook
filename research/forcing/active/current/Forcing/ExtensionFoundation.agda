{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.ExtensionFoundation {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Names 𝒮 using ( Support )
open import Forcing.EntryInduction 𝒮 using ( MembershipInduction )
open import Forcing.Definability 𝒮 using ( from-reading )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic )
import Forcing.FoundationForcing
import Forcing.ConditionOrder
import Forcing.AtomicRegularity
import Forcing.Definability
import Forcing.ExtensionOperations

open hPropView 𝒮
open At S id using ( _⊨_ )

open import Forcing.FoundationForcing 𝒮 public
  using ( MinName; minNameAt; Possible; possibleAt; minimumFormula; minimum-reading; possibleFormula; possible-reading )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
  (induction : MembershipInduction) where

  private module Minimum = Forcing.FoundationForcing.WithOperations 𝒮 reflect realize pairing separate unite power induction using ( module AtOrder )
  private module Quotients = Forcing.ExtensionOperations.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtGeneric )

  module AtGeneric (lem : LEM ℓ) (B R z : S) (order : ConditionOrder B R z)
    (U : S → hProp ℓ) (generic : Generic B R z U) where

    module Extension = Quotients.AtGeneric lem B R z order U generic
    open Extension public
      using ( ValidName; Carrier; value; membership; structure; extensional; point
            ; value-equality; value-membership; representative; value-entry-reading
            ; names; values; EnvVal; env-values; lift-environment; lift-formula; literal-truth
            ; hasSeparation; hasPower; hasEmpty; hasPair; hasUnion; source-value
            ; emptyName; pairName; orderedName; ordered-name-value )
    module WithConstants {κ} (K : Type κ) (ν : K → ValidName) = Extension.WithConstants K ν
    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense )
    private module Core = Minimum.AtOrder lem B R z order using ( minimum-density )
    private module Regularity = Forcing.AtomicRegularity.AtOrder 𝒮 B R z order using ( membership-lower )
    private module Definitions = Forcing.Definability.AtOrder 𝒮 B R z order using ( module WithSeparation )
    private module Separated = Definitions.WithSeparation separate using ( module AtGeneric )
    private module Decisions = Separated.AtGeneric lem U generic using ( generic-pick )
    open Generic generic using ( proper; directed )

    FoundationWitness : Carrier → Carrier → hProp ℓ
    FoundationWitness X x = membership x X
      ⊓ (∀[ y ∶ Carrier ] membership y X ⇒ (membership y x ⇒ ⊥ {ℓ}))

    private
      minima : ValidName → S → hProp ℓ
      minima t p = ∃[ a ∶ S ] MinName B R z p a (fst t)

      minimum-density : (t : ValidName) (A : S) → ⟨ Support B A ⟩ → ⟨ fst t ∈ˢ A ⟩
        → (s : ValidName) (b : S) → ⟨ Entry (fst s) b (fst t) ⟩ → ⟨ U b ⟩
        → ⟨ Conditions.Dense (minima t) b ⟩
      minimum-density t A supported htA s b entry hb =
        Core.minimum-density (fst t) A supported htA (fst s) b entry (fst (proper b hb))

      foundation-at-entry : (t : ValidName) (A : S) → ⟨ Support B A ⟩ → ⟨ fst t ∈ˢ A ⟩
        → (s : ValidName) (b : S) → ⟨ Entry (fst s) b (fst t) ⟩ → ⟨ U b ⟩
        → ⟨ ∃[ x ∶ Carrier ] FoundationWitness (value t) x ⟩
      foundation-at-entry t A supported htA s b entry hb = rec₁ target-isProp
        (λ { (p , hp , ha) → rec₁ target-isProp
          (λ { (a , name , ham , minimum) →
            let d = a , name
            in ∣ value d , subst ⟨_⟩ (sym (value-membership d t)) ∣ p , hp , ham ∣₁ ,
              (λ y hy hya → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
                (λ { (c , hc) → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
                  (λ { (w , child , hw , equal) → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
                    (λ { (q , hq , hqt) → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
                      (λ { (r , hr , hrp , hrq) → minimum (fst c) w child r hrp
                        (Regularity.membership-lower (fst c) (fst t) q r (fst hqt) hrq hqt) })
                      (directed p q hp hq) })
                    (subst ⟨_⟩ (value-membership c t)
                      (subst (λ v → ⟨ membership v (value t) ⟩) (sym equal) hy)) }) hc })
                (subst ⟨_⟩ (value-entry-reading d y) hya)) ∣₁ }) ha })
        (Decisions.generic-pick (minima t)
          (from-reading (minima t) (minimumFormula B R z (fst t)) (minimum-reading B R z (fst t)))
          b hb (minimum-density t A supported htA s b entry hb))
        where
        target-isProp = ⟨ ∃[ x ∶ Carrier ] FoundationWitness (value t) x ⟩isProp

      foundation-at-name : (t : ValidName) → ⟨ ∃[ x ∶ Carrier ] membership x (value t) ⟩
        → ⟨ ∃[ x ∶ Carrier ] FoundationWitness (value t) x ⟩
      foundation-at-name t nonempty = rec₁ target-isProp
        (λ { (A , htA , supported) → rec₁ target-isProp
          (λ { (x , member) → rec₁ target-isProp
            (λ { (s , hb) → rec₁ target-isProp
              (λ { (b , entry , hb , equal) → foundation-at-entry t A supported htA s b entry hb }) hb })
            (subst ⟨_⟩ (value-entry-reading t x) member) }) nonempty }) (snd t)
        where
        target-isProp = ⟨ ∃[ x ∶ Carrier ] FoundationWitness (value t) x ⟩isProp

    hasFoundation : (X : Carrier) → ⟨ ∃[ x ∶ Carrier ] membership x X ⟩
      → ⟨ ∃[ x ∶ Carrier ] FoundationWitness X x ⟩
    hasFoundation X nonempty = rec₁ ⟨ ∃[ x ∶ Carrier ] FoundationWitness X x ⟩isProp
      (λ { (t , equal) → subst (λ a → ⟨ ∃[ x ∶ Carrier ] FoundationWitness a x ⟩) equal
        (foundation-at-name t
          (subst (λ a → ⟨ ∃[ x ∶ Carrier ] membership x a ⟩) (sym equal) nonempty)) }) (representative X)
