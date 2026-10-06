{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.ExtensionOperations {ℓ} (𝒮 : ZFStructure ℓ) where

open import FOL.ZFStructure using ( module hPropStructure )
open import FOL.Syntax using ( Formula; ⊥̇ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Names 𝒮 using ( Name; Support )
open import Forcing.ExtensionSeparation 𝒮 using ( Source )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic )
open import Cubical.Foundations.Prelude using ( isPropIsContr )
import Forcing.NameUnions
import Forcing.NamePairs
import Forcing.Names
import Forcing.ExtensionPower

open hPropStructure 𝒮
open At S id using ( _⊨_ )

open import Forcing.NameUnions 𝒮 public using ( UnionSource; unionAt; unionFormula; union-reading )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Unions = Forcing.NameUnions.WithOperations 𝒮 reflect realize pairing separate unite power using ( unionRoot; union-root-entry; union-root-name )
  private module Pairs = Forcing.NamePairs.WithOperations 𝒮 reflect realize pairing separate unite power using ( pairRoot; pair-root-entry; pair-root-name )
  private module Names = Forcing.Names.WithEquality 𝒮 reflect realize using ( name-entry; support-entry; module WithOperations )
  private module Supports = Names.WithOperations pairing unite using ( name-empty )
  private module Quotients = Forcing.ExtensionPower.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtGeneric )

  module AtGeneric (lem : LEM ℓ) (B R z : S) (order : ConditionOrder B R z)
    (U : S → hProp ℓ) (generic : Generic B R z U) where

    module Extension = Quotients.AtGeneric lem B R z order U generic
    open Extension public
      using ( ValidName; Carrier; value; membership; structure; extensional; point
            ; value-equality; value-membership; representative; value-entry-reading
            ; names; values; EnvVal; env-values; lift-environment; lift-formula; literal-truth
            ; hasSeparation; hasPower; source-value )
    module WithConstants {κ} (K : Type κ) (ν : K → ValidName) = Extension.WithConstants K ν
    open hPropStructure structure using () renaming ( _≈ˢ_ to _≈ᴺ_ )
    open import FOL.ZFModel structure using ( setOf-unique ) renaming ( SetOf to SetOfᴺ )
    open import Forcing.Coding structure using () renaming ( Pair to Pairᴺ; Singleton to Singletonᴺ; KPair to KPairᴺ )
    open Generic generic using ( proper; inhabited; directed )

    private
      value-same-root : (s t : ValidName) → fst s ≡ fst t → value s ≡ value t
      value-same-root s t equal = cong value (Σ≡Prop (λ a → ⟨ Name B a ⟩isProp) equal)

      source-name : (t : ValidName) (a p : S) → ⟨ Source B R z (fst t) a p ⟩ → ⟨ Name B a ⟩
      source-name t a p = rec₁ ⟨ Name B a ⟩isProp
        (λ { (b , entry , below) → fst (Names.name-entry B (fst t) a b (snd t) entry) })

    emptyName : ValidName
    emptyName = e , Supports.name-empty B e empty
      where
      e = ℩ (separate B ⊥̇)
      empty : (q : S) → ⟨ q ∈ˢ e ⟩ → ⟨ ⊥ {ℓ} ⟩
      empty q member = snd (subst ⟨_⟩ (℩-spec (separate B ⊥̇) q) member)

    empty-name-reading : (x : Carrier) → membership x (value emptyName) ≡ ⊥ {ℓ}
    empty-name-reading x = ⇔toPath forward ⊥*-rec
      where
      forward : ⟨ membership x (value emptyName) ⟩ → ⟨ ⊥ {ℓ} ⟩
      forward member = rec₁ ⟨ ⊥ {ℓ} ⟩isProp
        (λ { (s , hp) → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
          (λ { (p , entry , hp , equal) → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
            (λ { (q , hq , pair) → snd (subst ⟨_⟩ (℩-spec (separate B ⊥̇) q) hq) }) entry }) hp })
        (subst ⟨_⟩ (value-entry-reading emptyName x) member)

    hasEmpty : isContr (SetOfᴺ (λ x → ⊥ {ℓ}))
    hasEmpty = setOf-unique (λ {x} {y} → extensional x y) (λ x → ⊥ {ℓ})
      (value emptyName , empty-name-reading)

    pairName : ValidName → ValidName → ValidName
    pairName s t = Pairs.pairRoot B (fst s) (fst t) ,
      Pairs.pair-root-name B (fst s) (fst t) (snd s) (snd t)

    pair-name-reading : (s t : ValidName) (x : Carrier)
      → membership x (value (pairName s t)) ≡ ((x ≈ᴺ value s) ⊔ (x ≈ᴺ value t))
    pair-name-reading s t x = ⇔toPath forward backward
      where
      target = (x ≈ᴺ value s) ⊔ (x ≈ᴺ value t)
      P = pairName s t

      forward : ⟨ membership x (value P) ⟩ → ⟨ target ⟩
      forward member = rec₁ ⟨ target ⟩isProp
        (λ { (d , hp) → rec₁ ⟨ target ⟩isProp
          (λ { (p , entry , hp , equal) → map₁
            (λ { (inl h) → inl (sym equal ∙ value-same-root d s (reflect (fst d) (fst s) h))
               ; (inr h) → inr (sym equal ∙ value-same-root d t (reflect (fst d) (fst t) h)) })
            (snd (subst ⟨_⟩ (Pairs.pair-root-entry B (fst s) (fst t) (fst d) p) entry)) }) hp })
        (subst ⟨_⟩ (value-entry-reading P x) member)

      backward : ⟨ target ⟩ → ⟨ membership x (value P) ⟩
      backward = rec₁ ⟨ membership x (value P) ⟩isProp
        (λ { (inl equal) → rec₁ ⟨ membership x (value P) ⟩isProp
              (λ { (p , hp) → subst ⟨_⟩ (sym (value-entry-reading P x))
                ∣ s , ∣ p , subst ⟨_⟩
                  (sym (Pairs.pair-root-entry B (fst s) (fst t) (fst s) p))
                  (fst (proper p hp) , ∣ inl (realize (fst s) (fst s) refl) ∣₁) , hp , sym equal ∣₁ ∣₁ }) inhabited
           ; (inr equal) → rec₁ ⟨ membership x (value P) ⟩isProp
              (λ { (p , hp) → subst ⟨_⟩ (sym (value-entry-reading P x))
                ∣ t , ∣ p , subst ⟨_⟩
                  (sym (Pairs.pair-root-entry B (fst s) (fst t) (fst t) p))
                  (fst (proper p hp) , ∣ inr (realize (fst t) (fst t) refl) ∣₁) , hp , sym equal ∣₁ ∣₁ }) inhabited })

    pair-name-pair : (s t : ValidName) → ⟨ Pairᴺ (value (pairName s t)) (value s) (value t) ⟩
    pair-name-pair s t =
      subst ⟨_⟩ (sym (pair-name-reading s t (value s))) ∣ inl refl ∣₁ ,
      subst ⟨_⟩ (sym (pair-name-reading s t (value t))) ∣ inr refl ∣₁ ,
      λ x h → subst ⟨_⟩ (pair-name-reading s t x) h

    orderedName : ValidName → ValidName → ValidName
    orderedName s t = pairName (pairName s s) (pairName s t)

    ordered-name-value : (s t : ValidName)
      → ⟨ KPairᴺ (value (orderedName s t)) (value s) (value t) ⟩
    ordered-name-value s t = ∣ value (pairName s s) , fst outer , singleton ∣₁ ,
      ∣ value (pairName s t) , fst (snd outer) , pair-name-pair s t ∣₁ ,
      λ x hx → map₁
        (λ { (inl equal) → inl (subst (λ v → ⟨ Singletonᴺ v (value s) ⟩) (sym equal) singleton)
           ; (inr equal) → inr (subst (λ v → ⟨ Pairᴺ v (value s) (value t) ⟩)
              (sym equal) (pair-name-pair s t)) }) (snd (snd outer) x hx)
      where
      outer = pair-name-pair (pairName s s) (pairName s t)
      singleton : ⟨ Singletonᴺ (value (pairName s s)) (value s) ⟩
      singleton = fst (pair-name-pair s s) , λ x hx → rec₁ ⟨ x ≈ᴺ value s ⟩isProp
        (λ { (inl equal) → equal ; (inr equal) → equal }) (snd (snd (pair-name-pair s s)) x hx)

    private
      pair-at-names : (s t : ValidName)
        → isContr (SetOfᴺ (λ x → (x ≈ᴺ value s) ⊔ (x ≈ᴺ value t)))
      pair-at-names s t = setOf-unique (λ {x} {y} → extensional x y)
        (λ x → (x ≈ᴺ value s) ⊔ (x ≈ᴺ value t))
        (value (pairName s t) , pair-name-reading s t)

    hasPair : (a b : Carrier) → isContr (SetOfᴺ (λ x → (x ≈ᴺ a) ⊔ (x ≈ᴺ b)))
    hasPair a b = rec₁ isPropIsContr
      (λ { (s , equal-a) → rec₁ isPropIsContr
        (λ { (t , equal-b) → subst (λ y → isContr (SetOfᴺ (λ x → (x ≈ᴺ a) ⊔ (x ≈ᴺ y)))) equal-b
          (subst (λ y → isContr (SetOfᴺ (λ x → (x ≈ᴺ y) ⊔ (x ≈ᴺ value t)))) equal-a
            (pair-at-names s t)) }) (representative b) }) (representative a)

    unionName : (A : S) → ⟨ Support B A ⟩ → ValidName → ValidName
    unionName A supported t = Unions.unionRoot A B R z (fst t) ,
      Unions.union-root-name A B R z (fst t) supported

    union-name-reading : (A : S) (supported : ⟨ Support B A ⟩) (t : ValidName)
      → ⟨ fst t ∈ˢ A ⟩ → (x : Carrier)
      → membership x (value (unionName A supported t))
        ≡ (∃[ y ∶ Carrier ] membership y (value t) ⊓ membership x y)
    union-name-reading A supported t htA x = ⇔toPath forward backward
      where
      P = unionName A supported t
      target = ∃[ y ∶ Carrier ] membership y (value t) ⊓ membership x y

      forward : ⟨ membership x (value P) ⟩ → ⟨ target ⟩
      forward member = rec₁ ⟨ target ⟩isProp
        (λ { (d , hp) → rec₁ ⟨ target ⟩isProp
          (λ { (p , entry , hp , equal) → map₁
            (λ { (a , first , second) →
              let s = a , source-name t a p first
              in value s , source-value t s p hp first ,
                subst (λ v → ⟨ membership v (value s) ⟩) equal (source-value s d p hp second) })
            (snd (snd (subst ⟨_⟩ (Unions.union-root-entry A B R z (fst t) (fst d) p) entry))) }) hp })
        (subst ⟨_⟩ (value-entry-reading P x) member)

      backward : ⟨ target ⟩ → ⟨ membership x (value P) ⟩
      backward = rec₁ ⟨ membership x (value P) ⟩isProp
        (λ { (y , hy , hx) → rec₁ ⟨ membership x (value P) ⟩isProp
          (λ { (a , hc) → rec₁ ⟨ membership x (value P) ⟩isProp
            (λ { (c , entry-a , hc , equal-a) → rec₁ ⟨ membership x (value P) ⟩isProp
              (λ { (s , hd) → rec₁ ⟨ membership x (value P) ⟩isProp
                (λ { (d , entry-s , hd , equal-s) → rec₁ ⟨ membership x (value P) ⟩isProp
                  (λ { (p , hp , hpc , hpd) →
                    let haA = fst (Names.support-entry B A (fst t) (fst a) c supported htA entry-a)
                        hsA = fst (Names.support-entry B A (fst a) (fst s) d supported haA entry-s)
                        new-entry = subst ⟨_⟩ (sym (Unions.union-root-entry A B R z (fst t) (fst s) p))
                          (hsA , fst (proper p hp) ,
                            ∣ fst a , ∣ c , entry-a , hpc ∣₁ , ∣ d , entry-s , hpd ∣₁ ∣₁)
                    in subst ⟨_⟩ (sym (value-entry-reading P x))
                      ∣ s , ∣ p , new-entry , hp , equal-s ∣₁ ∣₁ }) (directed c d hc hd) }) hd })
              (subst ⟨_⟩ (value-entry-reading a x)
                (subst (λ v → ⟨ membership x v ⟩) (sym equal-a) hx)) }) hc })
          (subst ⟨_⟩ (value-entry-reading t y) hy) })

    private
      union-at-name : (t : ValidName)
        → isContr (SetOfᴺ (λ x → ∃[ y ∶ Carrier ] membership y (value t) ⊓ membership x y))
      union-at-name t = rec₁ isPropIsContr
        (λ { (A , htA , supported) → setOf-unique (λ {x} {y} → extensional x y)
          (λ x → ∃[ y ∶ Carrier ] membership y (value t) ⊓ membership x y)
          (value (unionName A supported t) , union-name-reading A supported t htA) }) (snd t)

    hasUnion : (a : Carrier)
      → isContr (SetOfᴺ (λ x → ∃[ y ∶ Carrier ] membership y a ⊓ membership x y))
    hasUnion a = rec₁ isPropIsContr
      (λ { (t , equal) → subst
        (λ b → isContr (SetOfᴺ (λ x → ∃[ y ∶ Carrier ] membership y b ⊓ membership x y))) equal
        (union-at-name t) }) (representative a)
