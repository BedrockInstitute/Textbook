{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.OrdinalSyntax {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.Transitivity 𝒮 using ( Transitive; transitiveAt )

open hPropView 𝒮 hiding ( Transitive )
Irreflexive : S → hProp ℓ
Irreflexive A = ∀[ x ∶ S ] (x ∈ˢ A) ⇒ ((x ∈ˢ x) ⇒ ⊥ {ℓ})

RelationTransitive : S → hProp ℓ
RelationTransitive A = ∀[ x ∶ S ] (x ∈ˢ A) ⇒ (∀[ y ∶ S ] (y ∈ˢ A) ⇒
  (∀[ z ∶ S ] (z ∈ˢ A) ⇒ ((x ∈ˢ y) ⇒ ((y ∈ˢ z) ⇒ (x ∈ˢ z)))))

Comparable : S → hProp ℓ
Comparable A = ∀[ x ∶ S ] (x ∈ˢ A) ⇒ (∀[ y ∶ S ] (y ∈ˢ A) ⇒
  ((x ≈ˢ y) ⊔ ((x ∈ˢ y) ⊔ (y ∈ˢ x))))

Minimum : S → hProp ℓ
Minimum A = ∀[ D ∶ S ] ((D ⊆ˢ A) ⊓ (∃[ x ∶ S ] x ∈ˢ D)) ⇒
  (∃[ x ∶ S ] (x ∈ˢ D) ⊓ (∀[ y ∶ S ] (y ∈ˢ D) ⇒ ((y ∈ˢ x) ⇒ ⊥ {ℓ})))

MembershipLinear : S → hProp ℓ
MembershipLinear A = Irreflexive A ⊓ (RelationTransitive A ⊓ Comparable A)

MembershipOrder : S → hProp ℓ
MembershipOrder A = MembershipLinear A ⊓ Minimum A

Ordinal : S → hProp ℓ
Ordinal A = Transitive A ⊓ MembershipOrder A

linearAt : ∀ {κ} {K : Type κ} {n} → Fin n → Formula K n
linearAt A = (∀̇∈ (var A) ((var zero ∈̇ var zero) ⇒̇ ⊥̇)) ∧̇
  ((∀̇∈ (var A) (∀̇∈ (var (suc A)) (∀̇∈ (var (suc (suc A)))
    ((var (suc (suc zero)) ∈̇ var (suc zero)) ⇒̇
      ((var (suc zero) ∈̇ var zero) ⇒̇ (var (suc (suc zero)) ∈̇ var zero)))))) ∧̇
  (∀̇∈ (var A) (∀̇∈ (var (suc A))
    ((var (suc zero) ≐ var zero) ∨̇
      ((var (suc zero) ∈̇ var zero) ∨̇ (var zero ∈̇ var (suc zero)))))))

membershipMinimumAt : ∀ {κ} {K : Type κ} {n} → Fin n → Formula K n
membershipMinimumAt A = ∀̇
  (((∀̇∈ (var zero) (var zero ∈̇ var (suc (suc A))))
    ∧̇ (∃̇ (var zero ∈̇ var (suc zero)))) ⇒̇
  ∃̇ ((var zero ∈̇ var (suc zero)) ∧̇
    ∀̇∈ (var (suc zero)) ((var zero ∈̇ var (suc zero)) ⇒̇ ⊥̇)))

membershipOrderAt : ∀ {κ} {K : Type κ} {n} → Fin n → Formula K n
membershipOrderAt A = linearAt A ∧̇ membershipMinimumAt A

ordinalAt : ∀ {κ} {K : Type κ} {n} → Fin n → Formula K n
ordinalAt A = transitiveAt A ∧̇ membershipOrderAt A

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  open At K ι using ( _⊨_ )

  linear-reading : ∀ {n} (A : Fin n) (γ : Vec S n)
    → (γ ⊨ linearAt A) ≡ MembershipLinear (lookup A γ)
  linear-reading A γ = refl

  minimum-reading : ∀ {n} (A : Fin n) (γ : Vec S n)
    → (γ ⊨ membershipMinimumAt A) ≡ Minimum (lookup A γ)
  minimum-reading A γ = refl

  order-reading : ∀ {n} (A : Fin n) (γ : Vec S n)
    → (γ ⊨ membershipOrderAt A) ≡ MembershipOrder (lookup A γ)
  order-reading A γ = refl

  ordinal-reading : ∀ {n} (A : Fin n) (γ : Vec S n)
    → (γ ⊨ ordinalAt A) ≡ Ordinal (lookup A γ)
  ordinal-reading A γ = refl

ordinal-transitive : (A : S) → ⟨ Ordinal A ⟩ → ⟨ Transitive A ⟩
ordinal-transitive A = fst

ordinal-irreflexive : (A : S) → ⟨ Ordinal A ⟩ → ⟨ Irreflexive A ⟩
ordinal-irreflexive A ordinal = fst (fst (snd ordinal))

ordinal-relation-transitive : (A : S) → ⟨ Ordinal A ⟩ → ⟨ RelationTransitive A ⟩
ordinal-relation-transitive A ordinal = fst (snd (fst (snd ordinal)))

ordinal-comparable : (A : S) → ⟨ Ordinal A ⟩ → ⟨ Comparable A ⟩
ordinal-comparable A ordinal = snd (snd (fst (snd ordinal)))

ordinal-minimum : (A : S) → ⟨ Ordinal A ⟩ → ⟨ Minimum A ⟩
ordinal-minimum A ordinal = snd (snd ordinal)
