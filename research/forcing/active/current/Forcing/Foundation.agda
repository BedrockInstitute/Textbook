{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.Foundation {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; _∈̇_; _⇒̇_; ∃̇_ )
open import FOL.Semantics 𝒮 using ( module At )
open import Forcing.AxiomSyntax using ( minimumAt )
open import Forcing.Coding 𝒮 using ( unary; unary-reading )
open import Forcing.EntryInduction 𝒮 using ( MembershipInduction )

open hPropView 𝒮
open At S id using ( _⊨_ )

Minimum : S → S → hProp ℓ
Minimum D x = (x ∈ˢ D) ⊓ (∀[ y ∶ S ] (y ∈ˢ D) ⇒ ((y ∈ˢ x) ⇒ ⊥ {ℓ}))

minimum-reading : ∀ {n} (D x : Fin n) (γ : Vec S n)
  → (γ ⊨ minimumAt D x) ≡ Minimum (lookup D γ) (lookup x γ)
minimum-reading D x γ = refl

HasFoundation : Type ℓ
HasFoundation = (D : S) → ⟨ ∃[ x ∶ S ] x ∈ˢ D ⟩ → ⟨ ∃[ x ∶ S ] Minimum D x ⟩

module WithInduction (induction : MembershipInduction) (lem : LEM ℓ) where

  hasFoundation : HasFoundation
  hasFoundation D nonempty = rec₁ ⟨ ∃[ x ∶ S ] Minimum D x ⟩isProp
    (λ { (x , hx) → all x hx }) nonempty
    where
    schema : Formula S 2
    schema = (var zero ∈̇ var (suc zero)) ⇒̇ ∃̇ minimumAt (suc (suc zero)) zero

    φ : Formula S 1
    φ = unary schema (D ∷ [])

    reading : (x : S) → ((x ∷ []) ⊨ φ) ≡ ((x ∈ˢ D) ⇒ (∃[ z ∶ S ] Minimum D z))
    reading x = unary-reading schema (D ∷ []) x

    step : (x : S) → ((y : S) → ⟨ y ∈ˢ x ⟩ → ⟨ (y ∷ []) ⊨ φ ⟩) → ⟨ (x ∷ []) ⊨ φ ⟩
    step x ih = subst ⟨_⟩ (sym (reading x)) decide
      where
      decide : ⟨ (x ∈ˢ D) ⇒ (∃[ z ∶ S ] Minimum D z) ⟩
      decide hx with lem (∃[ y ∶ S ] (y ∈ˢ x) ⊓ (y ∈ˢ D))
      ... | yes common = rec₁ ⟨ ∃[ z ∶ S ] Minimum D z ⟩isProp
        (λ { (y , hy , hyD) → subst ⟨_⟩ (reading y) (ih y hy) hyD }) common
      ... | no disjoint = ∣ x , hx , (λ y hyD hy → ⊥₀-rec (disjoint ∣ y , hy , hyD ∣₁)) ∣₁

    all : (x : S) → ⟨ (x ∈ˢ D) ⇒ (∃[ z ∶ S ] Minimum D z) ⟩
    all x = subst ⟨_⟩ (reading x) (induction φ step x)
