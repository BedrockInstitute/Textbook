{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯; ⟨_⟩♯ )
open import FOL.ZFStructure using ( ZFStructure )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; _∨̄_; ¬¬♯; rec¬¬; map¬¬ )

module K11.SemanticTransport {ℓ} (𝒜 ℬ : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ)))
  (f : ZFStructure.S 𝒜 → ZFStructure.S ℬ)
  (onto : (b : ZFStructure.S ℬ) → ⟨ ¬¬♯ (Σ[ a ∶ ZFStructure.S 𝒜 ] (f a ≡ b)) ⟩♯)
  (equality : (a b : ZFStructure.S 𝒜)
    → ZFStructure._≈ˢ_ 𝒜 a b ≡ ZFStructure._≈ˢ_ ℬ (f a) (f b))
  (membership : (a b : ZFStructure.S 𝒜)
    → ZFStructure._∈ˢ_ 𝒜 a b ≡ ZFStructure._∈ˢ_ ℬ (f a) (f b)) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax
open import FOL.Manipulation.ConstantOccurrences using ( lookup-map )
import FOL.Semantics


private
  A = ZFStructure.S 𝒜
  B = ZFStructure.S ℬ
private module Inner = FOL.Semantics 𝒜 (stableTruth _) using ( module At )
private module Outer = FOL.Semantics ℬ (stableTruth _) using ( module At )

module At {ℓc} (K : Type ℓc) (ι : K → A) where
  open Inner.At K ι using () renaming ( _⊨_ to _⊨ᴬ_; ⟦_⟧ to ⟦_⟧ᴬ )
  open Outer.At K (λ k → f (ι k)) using ()
    renaming ( _⊨_ to _⊨ᴮ_; ⟦_⟧ to ⟦_⟧ᴮ )

  term : ∀ {n} (t : Term K n) (γ : Vec A n)
    → f (⟦ t ⟧ᴬ γ) ≡ ⟦ t ⟧ᴮ (map f γ)
  term (con k) γ = refl
  term (var i) γ = sym (lookup-map f γ i)

  member : ∀ {n} (t : Term K n) (a : A) (γ : Vec A n)
    → ZFStructure._∈ˢ_ 𝒜 a (⟦ t ⟧ᴬ γ)
      ≡ ZFStructure._∈ˢ_ ℬ (f a) (⟦ t ⟧ᴮ (map f γ))
  member t a γ = membership a (⟦ t ⟧ᴬ γ)
    ∙ cong (ZFStructure._∈ˢ_ ℬ (f a)) (term t γ)

  agree : ∀ {n} (φ : Formula K n) (γ : Vec A n)
    → (γ ⊨ᴬ φ) ≡ (map f γ ⊨ᴮ φ)
  agree (t ∈̇ u) γ = membership (⟦ t ⟧ᴬ γ) (⟦ u ⟧ᴬ γ)
    ∙ cong₂ (ZFStructure._∈ˢ_ ℬ) (term t γ) (term u γ)
  agree (t ≐ u) γ = equality (⟦ t ⟧ᴬ γ) (⟦ u ⟧ᴬ γ)
    ∙ cong₂ (ZFStructure._≈ˢ_ ℬ) (term t γ) (term u γ)
  agree (φ ∧̇ ψ) γ = cong₂ _∧̃_ (agree φ γ) (agree ψ γ)
  agree (φ ∨̇ ψ) γ = cong₂ _∨̄_ (agree φ γ) (agree ψ γ)
  agree (φ ⇒̇ ψ) γ = cong₂ _⇒̃_ (agree φ γ) (agree ψ γ)
  agree ⊥̇ γ = refl
  agree (∃̇ φ) γ = Ω♯≡ forward backward
    where
    forward : ⟨ γ ⊨ᴬ ∃̇ φ ⟩♯ → ⟨ map f γ ⊨ᴮ ∃̇ φ ⟩♯
    forward = map¬¬ (λ { (a , ha) → f a , subst ⟨_⟩♯ (agree φ (a ∷ γ)) ha })
    backward : ⟨ map f γ ⊨ᴮ ∃̇ φ ⟩♯ → ⟨ γ ⊨ᴬ ∃̇ φ ⟩♯
    backward = rec¬¬ (γ ⊨ᴬ ∃̇ φ) (λ { (b , hb) → map¬¬ (λ { (a , path) → a
      , subst ⟨_⟩♯ (sym (agree φ (a ∷ γ)))
          (subst (λ x → ⟨ (x ∷ map f γ) ⊨ᴮ φ ⟩♯) (sym path) hb) }) (onto b) })
  agree (∀̇ φ) γ = Ω♯≡ forward backward
    where
    forward : ⟨ γ ⊨ᴬ ∀̇ φ ⟩♯ → ⟨ map f γ ⊨ᴮ ∀̇ φ ⟩♯
    forward h b = rec¬¬ ((b ∷ map f γ) ⊨ᴮ φ)
      (λ { (a , path) → subst (λ x → ⟨ (x ∷ map f γ) ⊨ᴮ φ ⟩♯) path
        (subst ⟨_⟩♯ (agree φ (a ∷ γ)) (h a)) }) (onto b)
    backward : ⟨ map f γ ⊨ᴮ ∀̇ φ ⟩♯ → ⟨ γ ⊨ᴬ ∀̇ φ ⟩♯
    backward h a = subst ⟨_⟩♯ (sym (agree φ (a ∷ γ))) (h (f a))
  agree (∃̇∈ t φ) γ = Ω♯≡ forward backward
    where
    forward : ⟨ γ ⊨ᴬ ∃̇∈ t φ ⟩♯ → ⟨ map f γ ⊨ᴮ ∃̇∈ t φ ⟩♯
    forward = map¬¬ (λ { (a , ha , hφ) → f a
      , subst ⟨_⟩♯ (member t a γ) ha , subst ⟨_⟩♯ (agree φ (a ∷ γ)) hφ })
    backward : ⟨ map f γ ⊨ᴮ ∃̇∈ t φ ⟩♯ → ⟨ γ ⊨ᴬ ∃̇∈ t φ ⟩♯
    backward = rec¬¬ (γ ⊨ᴬ ∃̇∈ t φ) (λ { (b , hb , hφ) → map¬¬ (λ { (a , path) → a
      , subst ⟨_⟩♯ (sym (member t a γ))
          (subst (λ x → ⟨ ZFStructure._∈ˢ_ ℬ x (⟦ t ⟧ᴮ (map f γ)) ⟩♯) (sym path) hb)
      , subst ⟨_⟩♯ (sym (agree φ (a ∷ γ)))
          (subst (λ x → ⟨ (x ∷ map f γ) ⊨ᴮ φ ⟩♯) (sym path) hφ) }) (onto b) })
  agree (∀̇∈ t φ) γ = Ω♯≡ forward backward
    where
    forward : ⟨ γ ⊨ᴬ ∀̇∈ t φ ⟩♯ → ⟨ map f γ ⊨ᴮ ∀̇∈ t φ ⟩♯
    forward h b hb = rec¬¬ ((b ∷ map f γ) ⊨ᴮ φ)
      (λ { (a , path) → subst (λ x → ⟨ (x ∷ map f γ) ⊨ᴮ φ ⟩♯) path
        (subst ⟨_⟩♯ (agree φ (a ∷ γ)) (h a
          (subst ⟨_⟩♯ (sym (member t a γ))
            (subst (λ x → ⟨ ZFStructure._∈ˢ_ ℬ x (⟦ t ⟧ᴮ (map f γ)) ⟩♯) (sym path) hb)))) })
        (onto b)
    backward : ⟨ map f γ ⊨ᴮ ∀̇∈ t φ ⟩♯ → ⟨ γ ⊨ᴬ ∀̇∈ t φ ⟩♯
    backward h a ha = subst ⟨_⟩♯ (sym (agree φ (a ∷ γ)))
      (h (f a) (subst ⟨_⟩♯ (member t a γ) ha))
