{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ; _↾_ )

module K11.Elementarity {ℓ} (𝒮 : ZFStructureₕ ℓ)
  (P : ZFStructure.S 𝒮 → hProp ℓ) (lem : LEM ℓ) where

open import FOL.Syntax
open import FOL.Manipulation.Renaming using ( renameTm )
open import FOL.Manipulation.ConstantOccurrences using ( lookup-map )
import FOL.Semantics

private
  A = ZFStructure.S (𝒮 ↾ P)
  B = ZFStructure.S 𝒮
private module Inner = FOL.Semantics (𝒮 ↾ P) using ( module At )
private module Outer = FOL.Semantics 𝒮 using ( module At )

module At {ℓc} (K : Type ℓc) (ι : K → A) where
  open Inner.At K ι using () renaming ( _⊨_ to _⊨ᴬ_; ⟦_⟧ to ⟦_⟧ᴬ )
  open Outer.At K (λ k → fst (ι k)) using ()
    renaming ( _⊨_ to _⊨ᴮ_; ⟦_⟧ to ⟦_⟧ᴮ )

  Witness : Type (ℓ-max ℓc ℓ)
  Witness = ∀ {n} (φ : Formula K (suc n)) (γ : Vec A n)
    → ⟨ map fst γ ⊨ᴮ ∃̇ φ ⟩
    → ∥ Σ[ x ∶ A ] ⟨ (fst x ∷ map fst γ) ⊨ᴮ φ ⟩ ∥₁

  term : ∀ {n} (t : Term K n) (γ : Vec A n)
    → fst (⟦ t ⟧ᴬ γ) ≡ ⟦ t ⟧ᴮ (map fst γ)
  term (con k) γ = refl
  term (var i) γ = sym (lookup-map fst γ i)

  shifted : ∀ {n} (t : Term K n) (x : B) (γ : Vec B n)
    → ⟦ renameTm suc t ⟧ᴮ (x ∷ γ) ≡ ⟦ t ⟧ᴮ γ
  shifted (con k) x γ = refl
  shifted (var i) x γ = refl

  member : ∀ {n} (t : Term K n) (x : A) (γ : Vec A n)
    → ZFStructure._∈ˢ_ 𝒮 (fst x) (fst (⟦ t ⟧ᴬ γ))
      ≡ ZFStructure._∈ˢ_ 𝒮 (fst x) (⟦ t ⟧ᴮ (map fst γ))
  member t x γ = cong (ZFStructure._∈ˢ_ 𝒮 (fst x)) (term t γ)

  bounded : ∀ {n} (t : Term K n) (x : B) (γ : Vec B n)
    → ZFStructure._∈ˢ_ 𝒮 x (⟦ renameTm suc t ⟧ᴮ (x ∷ γ))
      ≡ ZFStructure._∈ˢ_ 𝒮 x (⟦ t ⟧ᴮ γ)
  bounded t x γ = cong (ZFStructure._∈ˢ_ 𝒮 x) (shifted t x γ)

  dne : (Q : hProp ℓ) → ((⟨ Q ⟩ → ⊥₀) → ⊥₀) → ⟨ Q ⟩
  dne Q h with lem Q
  ... | yes q = q
  ... | no nq = ⊥₀-rec (h nq)

  module FromWitness (witness : Witness) where

    agree : ∀ {n} (φ : Formula K n) (γ : Vec A n)
      → (γ ⊨ᴬ φ) ≡ (map fst γ ⊨ᴮ φ)
    agree (t ∈̇ u) γ = cong₂ (ZFStructure._∈ˢ_ 𝒮) (term t γ) (term u γ)
    agree (t ≐ u) γ = cong₂ (ZFStructure._≈ˢ_ 𝒮) (term t γ) (term u γ)
    agree (φ ∧̇ ψ) γ = cong₂ _⊓_ (agree φ γ) (agree ψ γ)
    agree (φ ∨̇ ψ) γ = cong₂ _⊔_ (agree φ γ) (agree ψ γ)
    agree (φ ⇒̇ ψ) γ = cong₂ _⇒_ (agree φ γ) (agree ψ γ)
    agree ⊥̇ γ = refl
    agree (∃̇ φ) γ = ⇔toPath forward backward
      where
      forward : ⟨ γ ⊨ᴬ ∃̇ φ ⟩ → ⟨ map fst γ ⊨ᴮ ∃̇ φ ⟩
      forward = map₁ (λ { (x , hx) → fst x , subst ⟨_⟩ (agree φ (x ∷ γ)) hx })
      backward : ⟨ map fst γ ⊨ᴮ ∃̇ φ ⟩ → ⟨ γ ⊨ᴬ ∃̇ φ ⟩
      backward h = map₁ (λ { (x , hx) → x , subst ⟨_⟩ (sym (agree φ (x ∷ γ))) hx })
        (witness φ γ h)
    agree (∀̇ φ) γ = ⇔toPath forward backward
      where
      forward : ⟨ γ ⊨ᴬ ∀̇ φ ⟩ → ⟨ map fst γ ⊨ᴮ ∀̇ φ ⟩
      forward h x = dne ((x ∷ map fst γ) ⊨ᴮ φ) (λ nx →
        rec₁ isProp⊥ (λ { (a , na) → ⊥*-rec (na
          (subst ⟨_⟩ (agree φ (a ∷ γ)) (h a))) })
          (witness (¬̇ φ) γ ∣ x , (λ hx → ⊥₀-rec (nx hx)) ∣₁))
      backward : ⟨ map fst γ ⊨ᴮ ∀̇ φ ⟩ → ⟨ γ ⊨ᴬ ∀̇ φ ⟩
      backward h a = subst ⟨_⟩ (sym (agree φ (a ∷ γ))) (h (fst a))
    agree (∃̇∈ t φ) γ = ⇔toPath forward backward
      where
      forward : ⟨ γ ⊨ᴬ ∃̇∈ t φ ⟩ → ⟨ map fst γ ⊨ᴮ ∃̇∈ t φ ⟩
      forward = map₁ (λ { (x , hx , hφ) → fst x
        , subst ⟨_⟩ (member t x γ) hx
        , subst ⟨_⟩ (agree φ (x ∷ γ)) hφ })
      backward : ⟨ map fst γ ⊨ᴮ ∃̇∈ t φ ⟩ → ⟨ γ ⊨ᴬ ∃̇∈ t φ ⟩
      backward h = map₁ (λ { (x , hx , hφ) → x
        , subst ⟨_⟩ (sym (member t x γ))
            (subst ⟨_⟩ (bounded t (fst x) (map fst γ)) hx)
        , subst ⟨_⟩ (sym (agree φ (x ∷ γ))) hφ })
        (witness ((var zero ∈̇ renameTm suc t) ∧̇ φ) γ
          (map₁ (λ { (x , hx , hφ) → x
            , subst ⟨_⟩ (sym (bounded t x (map fst γ))) hx , hφ }) h))
    agree (∀̇∈ t φ) γ = ⇔toPath forward backward
      where
      forward : ⟨ γ ⊨ᴬ ∀̇∈ t φ ⟩ → ⟨ map fst γ ⊨ᴮ ∀̇∈ t φ ⟩
      forward h x hx = dne ((x ∷ map fst γ) ⊨ᴮ φ) (λ nx →
        rec₁ isProp⊥ (λ { (a , ha , na) → ⊥*-rec (na
          (subst ⟨_⟩ (agree φ (a ∷ γ)) (h a
            (subst ⟨_⟩ (sym (member t a γ))
              (subst ⟨_⟩ (bounded t (fst a) (map fst γ)) ha))))) })
          (witness ((var zero ∈̇ renameTm suc t) ∧̇ ¬̇ φ) γ
            ∣ x , subst ⟨_⟩ (sym (bounded t x (map fst γ))) hx
              , (λ hφ → ⊥₀-rec (nx hφ)) ∣₁))
      backward : ⟨ map fst γ ⊨ᴮ ∀̇∈ t φ ⟩ → ⟨ γ ⊨ᴬ ∀̇∈ t φ ⟩
      backward h a ha = subst ⟨_⟩ (sym (agree φ (a ∷ γ)))
        (h (fst a) (subst ⟨_⟩ (member t a γ) ha))
