{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Infinity {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.AxiomSyntax public using ( emptyAt; successorAt; inductiveAt; infinitySentence )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Empty : S → Ω♯ (ℓ-suc ℓ)
Empty e = ∀̃[ x ∶ S ] (x ∈ˢ e) ⇒̃ ⊥̃

Successor : S → S → Ω♯ (ℓ-suc ℓ)
Successor x s = ∀̃[ y ∶ S ] ((y ∈ˢ s) ⇒̃ ((y ∈ˢ x) ∨̄ (y ≈ˢ x)))
  ∧̃ (((y ∈ˢ x) ∨̄ (y ≈ˢ x)) ⇒̃ (y ∈ˢ s))

Inductive : S → Ω♯ (ℓ-suc ℓ)
Inductive I = (∃̄[ e ∶ S ] (e ∈ˢ I) ∧̃ Empty e)
  ∧̃ (∀̃[ x ∶ S ] (x ∈ˢ I) ⇒̃ (∃̄[ s ∶ S ] (s ∈ˢ I) ∧̃ Successor x s))

empty-reading : ∀ {n} (e : Fin n) (γ : Vec S n) → (γ ⊨ emptyAt e) ≡ Empty (lookup e γ)
empty-reading e γ = refl

successor-reading : ∀ {n} (x s : Fin n) (γ : Vec S n)
  → (γ ⊨ successorAt x s) ≡ Successor (lookup x γ) (lookup s γ)
successor-reading x s γ = refl

inductive-reading : ∀ {n} (I : Fin n) (γ : Vec S n)
  → (γ ⊨ inductiveAt I) ≡ Inductive (lookup I γ)
inductive-reading I γ = refl

sentence-reading : ([] ⊨ infinitySentence) ≡ (∃̄[ I ∶ S ] Inductive I)
sentence-reading = refl

HasInfinity : Type (ℓ-suc ℓ)
HasInfinity = ⟨ ∃̄[ I ∶ S ] Inductive I ⟩♯

module WithChain
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (numeral : ℕ → S)
  (numeral-zero : (z : S) → ⟨ z ∈ˢ numeral zero ⟩♯ → ⊥₀)
  (numeral-suc : (n : ℕ) → ⟨ Successor (numeral n) (numeral (suc n)) ⟩♯)
  (ω : S) (omega-reading : (x : S)
    → (x ∈ˢ ω) ≡ (∃̄[ n ∶ Lift {ℓ-zero} {ℓ-suc ℓ} ℕ ] x ≈ˢ numeral (lower n))) where

  inductive-set : ⟨ Inductive ω ⟩♯
  inductive-set = ∣ numeral zero , member zero , (λ z hz → ⊥₀-rec (numeral-zero z hz)) ∣¬¬ ,
    λ x hx → map¬¬ (λ { (n , equal) → numeral (suc (lower n)) , member (suc (lower n)) ,
      subst (λ a → ⟨ Successor a (numeral (suc (lower n))) ⟩♯)
        (sym (reflect x (numeral (lower n)) equal)) (numeral-suc (lower n)) })
      (subst ⟨_⟩♯ (omega-reading x) hx)
    where
    member : (n : ℕ) → ⟨ numeral n ∈ˢ ω ⟩♯
    member n = subst ⟨_⟩♯ (sym (omega-reading (numeral n)))
      ∣ lift n , realize (numeral n) (numeral n) refl ∣¬¬

  hasInfinity : HasInfinity
  hasInfinity = ∣ ω , inductive-set ∣¬¬
