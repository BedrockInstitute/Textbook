{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.GenericQuotient {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce; MemForce )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Filter; Generic; Truth )
open import Cubical.HITs.SetQuotients.Base using ( _/_; [_]; eq/; squash/ )
open import Cubical.HITs.SetQuotients.Properties using ( rec2; effective; elimProp )
open import Cubical.Relation.Binary.Base using ( module BinaryRelation )
import Forcing.AtomicEquivalence
import Forcing.AtomicRegularity
import Forcing.Names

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

  module Equivalence = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  module Names = Forcing.Names.WithEquality 𝒮 reflect realize
  module Supports = Names.WithOperations pairing unite using ( name-empty )

  module AtFilter (B R z : S) (order : ConditionOrder B R z)
    (U : S → hProp ℓ) (filter : Filter B R z U) where

    module Equality = Equivalence.AtOrder B R z order using ( equality-dense; equality-lower; membership-left; membership-right; reflexive; symmetric; transitive; membership-entry )
    module Regularity = Forcing.AtomicRegularity.AtOrder 𝒮 B R z order using ( membership-lower; membership-dense )
    open Filter filter using ( inhabited; proper; directed )

    ValidName : Type ℓ
    ValidName = Σ[ s ∶ S ] ⟨ Name B s ⟩

    NameEquality : ValidName → ValidName → hProp ℓ
    NameEquality s t = Truth U (λ p → EqForce B R z p (fst s) (fst t))

    NameMembership : ValidName → ValidName → hProp ℓ
    NameMembership s t = Truth U (λ p → MemForce B R z p (fst s) (fst t))

    name-reflexive : (s : ValidName) → ⟨ NameEquality s s ⟩
    name-reflexive s = map₁ (λ { (p , hp) → p , hp ,
      Equality.reflexive p (fst s) (fst (proper p hp)) (snd s) }) inhabited

    name-symmetric : (s t : ValidName) → ⟨ NameEquality s t ⟩ → ⟨ NameEquality t s ⟩
    name-symmetric s t = map₁ (λ { (p , hp , he) → p , hp ,
      Equality.symmetric p (fst s) (fst t) (snd s) (snd t) he })

    name-transitive : (s t v : ValidName) → ⟨ NameEquality s t ⟩ → ⟨ NameEquality t v ⟩
      → ⟨ NameEquality s v ⟩
    name-transitive s t v left right = rec₁ ⟨ NameEquality s v ⟩isProp
      (λ { (p , hp , he) → rec₁ ⟨ NameEquality s v ⟩isProp
        (λ { (q , hq , hf) → map₁ (λ { (r , hr , hrp , hrq) → r , hr ,
          Equality.transitive r (fst s) (fst t) (fst v) (snd s) (snd t) (snd v)
            (Equality.equality-lower (fst s) (fst t) (snd s) (snd t) p r (fst he) hrp he)
            (Equality.equality-lower (fst t) (fst v) (snd t) (snd v) q r (fst hf) hrq hf) })
          (directed p q hp hq) }) right }) left

    private module Relation = BinaryRelation (λ s t → ⟨ NameEquality s t ⟩) using ( equivRel; isEquivRel )

    equivalence : Relation.isEquivRel
    equivalence = Relation.equivRel name-reflexive name-symmetric name-transitive

    private
      membership-left : (s a t : ValidName) → ⟨ NameEquality s a ⟩
        → ⟨ NameMembership s t ⟩ → ⟨ NameMembership a t ⟩
      membership-left s a t equality member = rec₁ ⟨ NameMembership a t ⟩isProp
        (λ { (p , hp , he) → rec₁ ⟨ NameMembership a t ⟩isProp
          (λ { (q , hq , hm) → map₁ (λ { (r , hr , hrp , hrq) → r , hr ,
            Equality.membership-left r (fst s) (fst a) (fst t) (snd s) (snd a) (snd t)
              (Equality.equality-lower (fst s) (fst a) (snd s) (snd a) p r (fst he) hrp he)
              (Regularity.membership-lower (fst s) (fst t) q r (fst hm) hrq hm) })
            (directed p q hp hq) }) member }) equality

      membership-right : (s t b : ValidName) → ⟨ NameEquality t b ⟩
        → ⟨ NameMembership s t ⟩ → ⟨ NameMembership s b ⟩
      membership-right s t b equality member = rec₁ ⟨ NameMembership s b ⟩isProp
        (λ { (p , hp , he) → rec₁ ⟨ NameMembership s b ⟩isProp
          (λ { (q , hq , hm) → map₁ (λ { (r , hr , hrp , hrq) → r , hr ,
            Equality.membership-right r (fst s) (fst t) (fst b) (snd s) (snd t) (snd b)
              (Equality.equality-lower (fst t) (fst b) (snd t) (snd b) p r (fst he) hrp he)
              (Regularity.membership-lower (fst s) (fst t) q r (fst hm) hrq hm) })
            (directed p q hp hq) }) member }) equality

    member-congr-left : (s a t : ValidName) → ⟨ NameEquality s a ⟩
      → NameMembership s t ≡ NameMembership a t
    member-congr-left s a t h = ⇔toPath (membership-left s a t h)
      (membership-left a s t (name-symmetric s a h))

    member-congr-right : (s t b : ValidName) → ⟨ NameEquality t b ⟩
      → NameMembership s t ≡ NameMembership s b
    member-congr-right s t b h = ⇔toPath (membership-right s t b h)
      (membership-right s b t (name-symmetric t b h))

    Carrier : Type ℓ
    Carrier = ValidName / (λ s t → ⟨ NameEquality s t ⟩)

    value : ValidName → Carrier
    value = [_]

    membership : Carrier → Carrier → hProp ℓ
    membership = rec2 isSetHProp NameMembership member-congr-left member-congr-right

    structure : ZFStructureₕ ℓ
    structure = record
      { S = Carrier
      ; isSetS = squash/
      ; _≈ˢ_ = λ x y → (x ≡ y) , squash/ x y
      ; _∈ˢ_ = membership
      }

    value-equality : (s t : ValidName)
      → ((value s ≡ value t) , squash/ (value s) (value t)) ≡ NameEquality s t
    value-equality s t = ⇔toPath (effective (λ s t → ⟨ NameEquality s t ⟩isProp) equivalence s t) (eq/ s t)

    value-membership : (s t : ValidName) → membership (value s) (value t) ≡ NameMembership s t
    value-membership s t = refl

    representative : (x : Carrier)
      → ⟨ ∃[ s ∶ ValidName ] ((value s ≡ x) , squash/ (value s) x) ⟩
    representative = elimProp (λ x →
      ⟨ ∃[ s ∶ ValidName ] ((value s ≡ x) , squash/ (value s) x) ⟩isProp)
      (λ s → ∣ s , refl ∣₁)

    point : (e : S) → ((q : S) → ⟨ q ∈ˢ e ⟩ → ⟨ ⊥ {ℓ} ⟩) → Carrier
    point e empty = value (e , Supports.name-empty B e empty)

  module AtGeneric (B R z : S) (order : ConditionOrder B R z)
    (U : S → hProp ℓ) (generic : Generic B R z U) = AtFilter B R z order U (Generic.filter generic)
