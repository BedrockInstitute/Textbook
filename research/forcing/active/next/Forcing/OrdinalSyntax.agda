{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.OrdinalSyntax {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( Ω♯⁺≡; ⟨_⟩♯; module Connectives )
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.Transitivity 𝒮 using ( Transitive; transitiveAt )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
Irreflexive : S → Ω♯⁺ ℓ
Irreflexive A = ∀̃[ x ∶ S ] (x ∈ˢ A) ⇒̃ ((x ∈ˢ x) ⇒̃ ⊥̃)

RelationTransitive : S → Ω♯⁺ ℓ
RelationTransitive A = ∀̃[ x ∶ S ] (x ∈ˢ A) ⇒̃ (∀̃[ y ∶ S ] (y ∈ˢ A) ⇒̃
  (∀̃[ z ∶ S ] (z ∈ˢ A) ⇒̃ ((x ∈ˢ y) ⇒̃ ((y ∈ˢ z) ⇒̃ (x ∈ˢ z)))))

Comparable : S → Ω♯⁺ ℓ
Comparable A = ∀̃[ x ∶ S ] (x ∈ˢ A) ⇒̃ (∀̃[ y ∶ S ] (y ∈ˢ A) ⇒̃
  ((x ≈ˢ y) ∨̃ ((x ∈ˢ y) ∨̃ (y ∈ˢ x))))

Minimum : S → Ω♯⁺ ℓ
Minimum A = ∀̃[ D ∶ S ] ((D ⊆ˢ A) ∧̃ (∃̃[ x ∶ S ] x ∈ˢ D)) ⇒̃
  (∃̃[ x ∶ S ] (x ∈ˢ D) ∧̃ (∀̃[ y ∶ S ] (y ∈ˢ D) ⇒̃ ((y ∈ˢ x) ⇒̃ ⊥̃)))

MembershipLinear : S → Ω♯⁺ ℓ
MembershipLinear A = Irreflexive A ∧̃ (RelationTransitive A ∧̃ Comparable A)

MembershipOrder : S → Ω♯⁺ ℓ
MembershipOrder A = MembershipLinear A ∧̃ Minimum A

Ordinal : S → Ω♯⁺ ℓ
Ordinal A = Transitive A ∧̃ MembershipOrder A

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
  linear-reading A γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  minimum-reading : ∀ {n} (A : Fin n) (γ : Vec S n)
    → (γ ⊨ membershipMinimumAt A) ≡ Minimum (lookup A γ)
  minimum-reading A γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  order-reading : ∀ {n} (A : Fin n) (γ : Vec S n)
    → (γ ⊨ membershipOrderAt A) ≡ MembershipOrder (lookup A γ)
  order-reading A γ = Ω♯⁺≡ (λ h → h) (λ h → h)

  ordinal-reading : ∀ {n} (A : Fin n) (γ : Vec S n)
    → (γ ⊨ ordinalAt A) ≡ Ordinal (lookup A γ)
  ordinal-reading A γ = Ω♯⁺≡ (λ h → h) (λ h → h)

ordinal-transitive : (A : S) → ⟨ Ordinal A ⟩♯ → ⟨ Transitive A ⟩♯
ordinal-transitive A = fst

ordinal-irreflexive : (A : S) → ⟨ Ordinal A ⟩♯ → ⟨ Irreflexive A ⟩♯
ordinal-irreflexive A ordinal = fst (fst (snd ordinal))

ordinal-relation-transitive : (A : S) → ⟨ Ordinal A ⟩♯ → ⟨ RelationTransitive A ⟩♯
ordinal-relation-transitive A ordinal = fst (snd (fst (snd ordinal)))

ordinal-comparable : (A : S) → ⟨ Ordinal A ⟩♯ → ⟨ Comparable A ⟩♯
ordinal-comparable A ordinal = snd (snd (fst (snd ordinal)))

ordinal-minimum : (A : S) → ⟨ Ordinal A ⟩♯ → ⟨ Minimum A ⟩♯
ordinal-minimum A ordinal = snd (snd ordinal)
