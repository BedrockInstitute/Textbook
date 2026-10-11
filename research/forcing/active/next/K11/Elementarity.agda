{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺; ∥_∥♯[_] )
open import FOL.ZFStructure using ( ZFStructure; _↾_ )

module K11.Elementarity {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ))
  (P : ZFStructure.S 𝒮 → Ω♯⁺ ℓ) (nr : NullResizing ℓ) where

open import FOL.Syntax
open import FOL.Manipulation.Renaming using ( renameTm )
open import FOL.Manipulation.ConstantOccurrences using ( lookup-map )
import FOL.Semantics
open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯⁺≡; ∣_∣♯; map♯; recΩ; module Connectives )
open import Forcing.ClassicalSheaf using ( byCases♯ )

open Connectives {ℓ} {ℓ-suc ℓ}

private
  A = ZFStructure.S (𝒮 ↾ (λ x → fst (P x)))
  B = ZFStructure.S 𝒮
private module Inner = FOL.Semantics (𝒮 ↾ (λ x → fst (P x))) (sheafTruth _) using ( module At )
private module Outer = FOL.Semantics 𝒮 (sheafTruth _) using ( module At )

module At {ℓc} (K : Type ℓc) (ι : K → A) where
  open Inner.At K ι using () renaming ( _⊨_ to _⊨ᴬ_; ⟦_⟧ to ⟦_⟧ᴬ )
  open Outer.At K (λ k → fst (ι k)) using ()
    renaming ( _⊨_ to _⊨ᴮ_; ⟦_⟧ to ⟦_⟧ᴮ )

  Witness : Type (ℓ-max ℓc (ℓ-suc ℓ))
  Witness = ∀ {n} (φ : Formula K (suc n)) (γ : Vec A n)
    → ⟨ map fst γ ⊨ᴮ ∃̇ φ ⟩♯
    → ∥ Σ[ x ∶ A ] ⟨ (fst x ∷ map fst γ) ⊨ᴮ φ ⟩♯ ∥♯[ ℓ ]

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

  dne : (Q : Ω♯⁺ ℓ) → (⟨ ¬̃ Q ⟩♯ → ⟨ ⊥̃ ⟩♯) → ⟨ Q ⟩♯
  dne Q h = byCases♯ nr Q Q (λ q → q) (λ nq → ⊥*-rec (h nq))

  module FromWitness (witness : Witness) where

    agree : ∀ {n} (φ : Formula K n) (γ : Vec A n)
      → (γ ⊨ᴬ φ) ≡ (map fst γ ⊨ᴮ φ)
    agree (t ∈̇ u) γ = cong₂ (ZFStructure._∈ˢ_ 𝒮) (term t γ) (term u γ)
    agree (t ≐ u) γ = cong₂ (ZFStructure._≈ˢ_ 𝒮) (term t γ) (term u γ)
    agree (φ ∧̇ ψ) γ = cong₂ _∧̃_ (agree φ γ) (agree ψ γ)
    agree (φ ∨̇ ψ) γ = cong₂ _∨̃_ (agree φ γ) (agree ψ γ)
    agree (φ ⇒̇ ψ) γ = cong₂ _⇒̃_ (agree φ γ) (agree ψ γ)
    agree ⊥̇ γ = refl
    agree (∃̇ φ) γ = Ω♯⁺≡ forward backward
      where
      forward : ⟨ γ ⊨ᴬ ∃̇ φ ⟩♯ → ⟨ map fst γ ⊨ᴮ ∃̇ φ ⟩♯
      forward = map♯ (λ { (x , hx) → fst x , subst ⟨_⟩♯ (agree φ (x ∷ γ)) hx })
      backward : ⟨ map fst γ ⊨ᴮ ∃̇ φ ⟩♯ → ⟨ γ ⊨ᴬ ∃̇ φ ⟩♯
      backward h = map♯ (λ { (x , hx) → x , subst ⟨_⟩♯ (sym (agree φ (x ∷ γ))) hx })
        (witness φ γ h)
    agree (∀̇ φ) γ = Ω♯⁺≡ forward backward
      where
      forward : ⟨ γ ⊨ᴬ ∀̇ φ ⟩♯ → ⟨ map fst γ ⊨ᴮ ∀̇ φ ⟩♯
      forward h x = dne ((x ∷ map fst γ) ⊨ᴮ φ) (λ nx →
        recΩ ⊥̃ (λ { (a , na) → ⊥*-rec (na
          (subst ⟨_⟩♯ (agree φ (a ∷ γ)) (h a))) })
          (witness (¬̇ φ) γ ∣ x , nx ∣♯))
      backward : ⟨ map fst γ ⊨ᴮ ∀̇ φ ⟩♯ → ⟨ γ ⊨ᴬ ∀̇ φ ⟩♯
      backward h a = subst ⟨_⟩♯ (sym (agree φ (a ∷ γ))) (h (fst a))
    agree (∃̇∈ t φ) γ = Ω♯⁺≡ forward backward
      where
      forward : ⟨ γ ⊨ᴬ ∃̇∈ t φ ⟩♯ → ⟨ map fst γ ⊨ᴮ ∃̇∈ t φ ⟩♯
      forward = map♯ (λ { (x , hx , hφ) → fst x
        , subst ⟨_⟩♯ (member t x γ) hx
        , subst ⟨_⟩♯ (agree φ (x ∷ γ)) hφ })
      backward : ⟨ map fst γ ⊨ᴮ ∃̇∈ t φ ⟩♯ → ⟨ γ ⊨ᴬ ∃̇∈ t φ ⟩♯
      backward h = map♯ (λ { (x , hx , hφ) → x
        , subst ⟨_⟩♯ (sym (member t x γ))
            (subst ⟨_⟩♯ (bounded t (fst x) (map fst γ)) hx)
        , subst ⟨_⟩♯ (sym (agree φ (x ∷ γ))) hφ })
        (witness ((var zero ∈̇ renameTm suc t) ∧̇ φ) γ
          (map♯ (λ { (x , hx , hφ) → x
            , subst ⟨_⟩♯ (sym (bounded t x (map fst γ))) hx , hφ }) h))
    agree (∀̇∈ t φ) γ = Ω♯⁺≡ forward backward
      where
      forward : ⟨ γ ⊨ᴬ ∀̇∈ t φ ⟩♯ → ⟨ map fst γ ⊨ᴮ ∀̇∈ t φ ⟩♯
      forward h x hx = dne ((x ∷ map fst γ) ⊨ᴮ φ) (λ nx →
        recΩ ⊥̃ (λ { (a , ha , na) → ⊥*-rec (na
          (subst ⟨_⟩♯ (agree φ (a ∷ γ)) (h a
            (subst ⟨_⟩♯ (sym (member t a γ))
              (subst ⟨_⟩♯ (bounded t (fst a) (map fst γ)) ha))))) })
          (witness ((var zero ∈̇ renameTm suc t) ∧̇ ¬̇ φ) γ
            ∣ x , subst ⟨_⟩♯ (sym (bounded t x (map fst γ))) hx
              , nx ∣♯))
      backward : ⟨ map fst γ ⊨ᴮ ∀̇∈ t φ ⟩♯ → ⟨ γ ⊨ᴬ ∀̇∈ t φ ⟩♯
      backward h a ha = subst ⟨_⟩♯ (sym (agree φ (a ∷ γ)))
        (h (fst a) (subst ⟨_⟩♯ (member t a γ) ha))
