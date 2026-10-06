{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.ExtensionPower {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; con; var; _∈̇_ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )

open import Forcing.Names 𝒮 using ( Support )
open import Forcing.NamePowers 𝒮 public using ( SubName; subNameAt; subNameFormula; sub-name-reading; powerFormula; power-reading )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic )
open import Cubical.Foundations.Prelude using ( isPropIsContr )
import Forcing.NameConstruction
import Forcing.NamePowers
import Forcing.ExtensionSeparation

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

  private module Construction = Forcing.NameConstruction.WithOperations 𝒮 reflect realize pairing separate unite power using ( adjoin-right )
  private module PowerNames = Forcing.NamePowers.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtParameters )
  private module Quotients = Forcing.ExtensionSeparation.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtGeneric )

  module AtGeneric (lem : LEM ℓ) (B R z : S) (order : ConditionOrder B R z)
    (U : S → hProp ℓ) (generic : Generic B R z U) where

    private module Powers = PowerNames.AtParameters B R z using ( pool; pool-intro; pool-supported; poolSupport; power-root-entry; power-root-name; powerRoot )

    module Extension = Quotients.AtGeneric lem B R z order U generic
    open Extension public
      using ( ValidName; Carrier; value; membership; structure; extensional; point
            ; value-equality; value-membership; representative; value-entry-reading
            ; names; values; EnvVal; env-values; lift-environment; lift-formula; literal-truth
            ; hasSeparation; source-value )
    module WithConstants {κ} (K : Type κ) (ν : K → ValidName) = Extension.WithConstants K ν
    private module Normalizers = Extension.WithConstants ValidName id using ( separation-name-bound; separation-name-reading; separation-name-source; separationName )
    open import FOL.ZFModel structure using ( setOf-unique )
      renaming ( SetOf to SetOfᴺ; _⊆ˢ_ to _⊆ᴺ_ )
    open Generic generic using ( proper; inhabited )

    open Powers public using ( pool; poolSupport; pool-supported )

    sub-name-value : (t s : ValidName) → ⟨ SubName B R z (fst t) (fst s) ⟩
      → ⟨ value s ⊆ᴺ value t ⟩
    sub-name-value t s sub x member = rec₁ ⟨ membership x (value t) ⟩isProp
      (λ { (d , hb) → rec₁ ⟨ membership x (value t) ⟩isProp
        (λ { (b , entry , hb , equal) → subst (λ v → ⟨ membership v (value t) ⟩) equal
          (source-value t d b hb (sub (fst d) b entry)) }) hb })
      (subst ⟨_⟩ (value-entry-reading s x) member)

    normalize : (A : S) (supported : ⟨ Support B A ⟩) (t : ValidName) → ⟨ fst t ∈ˢ A ⟩
      → (s : ValidName) → ⟨ value s ⊆ᴺ value t ⟩
      → Σ[ q ∶ ValidName ] ⟨ fst q ∈ˢ pool A ⟩
        × ⟨ SubName B R z (fst t) (fst q) ⟩ × (value q ≡ value s)
    normalize A supported t htA s subset = q , in-pool , sub , same-value
      where
      φ : Formula ValidName 1
      φ = var zero ∈̇ con s
      q : ValidName
      q = Normalizers.separationName φ [] t A supported

      in-pool : ⟨ fst q ∈ˢ pool A ⟩
      in-pool = Powers.pool-intro A (fst q)
        (Normalizers.separation-name-bound φ [] t A supported)

      sub : ⟨ SubName B R z (fst t) (fst q) ⟩
      sub = Normalizers.separation-name-source φ [] t A supported

      same-value : value q ≡ value s
      same-value = extensional (value q) (value s)
        (λ x → Normalizers.separation-name-reading φ [] [] (env-values []) t A htA supported x
          ∙ ⇔toPath snd (λ member → subset x member , member))

    powerName : (A : S) → ⟨ Support B A ⟩ → ValidName → S → ValidName
    powerName A supported t b = Powers.powerRoot A (fst t) b ,
      Powers.power-root-name A (fst t) b supported

    power-name-reading : (A : S) (supported : ⟨ Support B A ⟩) (t : ValidName)
      → ⟨ fst t ∈ˢ A ⟩ → (b : S) → ⟨ U b ⟩ → (x : Carrier)
      → membership x (value (powerName A supported t b)) ≡ (x ⊆ᴺ value t)
    power-name-reading A supported t htA b hb x = ⇔toPath forward backward
      where
      P = powerName A supported t b

      forward : ⟨ membership x (value P) ⟩ → ⟨ x ⊆ᴺ value t ⟩
      forward member = rec₁ ⟨ x ⊆ᴺ value t ⟩isProp
        (λ { (d , hp) → rec₁ ⟨ x ⊆ᴺ value t ⟩isProp
          (λ { (p , entry , hp , equal) →
            let body = subst ⟨_⟩ (Powers.power-root-entry A (fst t) b (fst d) p) entry
            in subst (λ v → ⟨ v ⊆ᴺ value t ⟩) equal
              (sub-name-value t d (snd (snd (snd (snd body))))) }) hp })
        (subst ⟨_⟩ (value-entry-reading P x) member)

      backward : ⟨ x ⊆ᴺ value t ⟩ → ⟨ membership x (value P) ⟩
      backward subset = rec₁ ⟨ membership x (value P) ⟩isProp
        (λ { (s , equal) →
          let normalized = normalize A supported t htA s
                (subst (λ v → ⟨ v ⊆ᴺ value t ⟩) (sym equal) subset)
              q = fst normalized
              in-pool = fst (snd normalized)
              sub = fst (snd (snd normalized))
              same = snd (snd (snd normalized))
              entry = subst ⟨_⟩ (sym (Powers.power-root-entry A (fst t) b (fst q) b))
                (Construction.adjoin-right A (pool A) (fst q) in-pool , fst (proper b hb) ,
                  realize b b refl , in-pool , sub)
          in subst ⟨_⟩ (sym (value-entry-reading P x))
            ∣ q , ∣ b , entry , hb , same ∙ equal ∣₁ ∣₁ }) (representative x)

    private
      power-at-name : (t : ValidName) → isContr (SetOfᴺ (λ x → x ⊆ᴺ value t))
      power-at-name t = rec₁ isPropIsContr
        (λ { (A , htA , supported) → rec₁ isPropIsContr
          (λ { (b , hb) → setOf-unique (λ {x} {y} → extensional x y) (λ x → x ⊆ᴺ value t)
            (value (powerName A supported t b) , power-name-reading A supported t htA b hb) }) inhabited }) (snd t)

    hasPower : (a : Carrier) → isContr (SetOfᴺ (λ x → x ⊆ᴺ a))
    hasPower a = rec₁ isPropIsContr
      (λ { (t , equal) → subst (λ b → isContr (SetOfᴺ (λ x → x ⊆ᴺ b))) equal
        (power-at-name t) }) (representative a)
