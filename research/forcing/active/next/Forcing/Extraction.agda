{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Extraction {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import Base.DoubleNegationSheaf using ( isNull; isSheaf; stable→null; ⟨_⟩♯; Ω♯≡ )
open import Base.InternalClassical using ( Stable≡; Unique; sheaf→extraction )
open import FOL.ZFStructure using ( stableTruth; Extracts )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; Extensionality; setOf-unique )
open import Forcing.Stable using ( stable; map¬¬; ¬¬♯; _∧̃_; _⇒̃_; ∀̃[∶]-syntax )
open ZFStructure 𝒮 using ( S; isSetS; _≈ˢ_; _∈ˢ_ )

stable≡ : ((x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y) → ((x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯) → Stable≡ S
stable≡ reflect realize x y nn = reflect x y (stable (x ≈ˢ y) λ k → nn λ e → k (realize x y e))

rec≡ : ((x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y) → ((x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
     → ∀ {ℓx} {X : Type ℓx} {x y : S} → (X → x ≡ y) → ⟨ ¬¬♯ X ⟩♯ → x ≡ y
rec≡ reflect realize {x = x} {y} f nn = stable≡ reflect realize x y λ ne → nn (rec₁ isProp⊥ λ v → ne (f v))

null≡ : ((x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y) → ((x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
      → (x y : S) → isNull (ℓ-suc ℓ) ((x ≡ y) , isSetS x y)
null≡ reflect realize x y = stable→null (ℓ-suc ℓ) ((x ≡ y) , isSetS x y) (stable≡ reflect realize x y)

Describes : (S → Ω♯ (ℓ-suc ℓ)) → S → Ω♯ (ℓ-suc ℓ)
Describes Q b = ∀̃[ x ∶ S ] ((x ∈ˢ b) ⇒̃ Q x) ∧̃ (Q x ⇒̃ (x ∈ˢ b))

opaque
  extracts : isSheaf (ℓ-suc ℓ) S → Extracts (stableTruth S)
  extracts describes = sheaf→extraction S describes

  uniquely : isSheaf (ℓ-suc ℓ) S → Extensionality → (Q : S → Ω♯ (ℓ-suc ℓ)) → ⟨ ¬¬♯ (SetOf Q) ⟩♯
           → isContr (SetOf Q)
  uniquely describes ext Q nn = setOf-unique ext Q (w .fst , λ x → Ω♯≡ (w .snd x .fst) (w .snd x .snd))
    where
    unique : Unique (Describes Q)
    unique b b′ h h′ = ext λ x → Ω♯≡ (λ m → h′ x .snd (h x .fst m)) (λ m → h x .snd (h′ x .fst m))
    w : Σ[ b ∶ S ] ⟨ Describes Q b ⟩♯
    w = sheaf→extraction S describes (Describes Q) unique
      (map¬¬ (λ v → v .fst , λ x → subst ⟨_⟩♯ (v .snd x) , subst ⟨_⟩♯ (sym (v .snd x))) nn)
