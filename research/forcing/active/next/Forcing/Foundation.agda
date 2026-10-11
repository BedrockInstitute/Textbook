{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Foundation {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∣_∣♯; recΩ; module Connectives )
open import FOL.Syntax using ( Formula; var; _∈̇_; _⇒̇_; ∃̇_ )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import Forcing.AxiomSyntax using ( minimumAt )
open import Forcing.Coding 𝒮 using ( unary; unary-reading )
open import Forcing.EntryInduction 𝒮 using ( MembershipInduction )
open import Forcing.ClassicalSheaf using ( byCases♯ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open At S id using ( _⊨_ )

Minimum : S → S → Ω♯⁺ ℓ
Minimum D x = (x ∈ˢ D) ∧̃ (∀̃[ y ∶ S ] (y ∈ˢ D) ⇒̃ ((y ∈ˢ x) ⇒̃ ⊥̃))

minimum-reading : ∀ {n} (D x : Fin n) (γ : Vec S n)
  → (γ ⊨ minimumAt D x) ≡ Minimum (lookup D γ) (lookup x γ)
minimum-reading D x γ = refl

HasFoundation : Type (ℓ-suc ℓ)
HasFoundation = (D : S) → ⟨ ∃̃[ x ∶ S ] x ∈ˢ D ⟩♯ → ⟨ ∃̃[ x ∶ S ] Minimum D x ⟩♯

module WithInduction (induction : MembershipInduction) (nr : NullResizing ℓ) where

  hasFoundation : HasFoundation
  hasFoundation D nonempty = recΩ (∃̃[ x ∶ S ] Minimum D x)
    (λ { (x , hx) → all x hx }) nonempty
    where
    schema : Formula S 2
    schema = (var zero ∈̇ var (suc zero)) ⇒̇ ∃̇ minimumAt (suc (suc zero)) zero

    φ : Formula S 1
    φ = unary schema (D ∷ [])

    reading : (x : S) → ((x ∷ []) ⊨ φ) ≡ ((x ∈ˢ D) ⇒̃ (∃̃[ z ∶ S ] Minimum D z))
    reading x = unary-reading schema (D ∷ []) x

    step : (x : S) → ((y : S) → ⟨ y ∈ˢ x ⟩♯ → ⟨ (y ∷ []) ⊨ φ ⟩♯) → ⟨ (x ∷ []) ⊨ φ ⟩♯
    step x ih = subst ⟨_⟩♯ (sym (reading x)) decide
      where
      decide : ⟨ (x ∈ˢ D) ⇒̃ (∃̃[ z ∶ S ] Minimum D z) ⟩♯
      decide hx = byCases♯ nr (∃̃[ y ∶ S ] (y ∈ˢ x) ∧̃ (y ∈ˢ D)) (∃̃[ z ∶ S ] Minimum D z)
        (recΩ (∃̃[ z ∶ S ] Minimum D z) λ { (y , hy , hyD) → subst ⟨_⟩♯ (reading y) (ih y hy) hyD })
        λ disjoint → ∣ x , hx , (λ y hyD hy → disjoint ∣ y , hy , hyD ∣♯) ∣♯

    all : (x : S) → ⟨ (x ∈ˢ D) ⇒̃ (∃̃[ z ∶ S ] Minimum D z) ⟩♯
    all x = subst ⟨_⟩♯ (reading x) (induction φ step x)
