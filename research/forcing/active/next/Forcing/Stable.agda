{-# OPTIONS --cubical --safe --guardedness #-}

module Forcing.Stable where

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯; ⟨_⟩♯; ∥_∥♯[_]; ∥∥♯→¬¬; module Connectives )
open import Base.InternalClassical public using ( _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; ¬¬♯ )
open import Base.InternalClassical using ( null→stable; Stable≡ )

module _ {ℓ : Level} where
  open Connectives {ℓ-suc ℓ} {ℓ-suc ℓ} public using ( ⊤̃; ⊥̃; _∧̃_; _⇒̃_; ¬̃_; ∀̃[]-syntax; ∀̃[∶]-syntax )

stable : ∀ {ℓ} (Q : Ω♯ ℓ) → ((⟨ Q ⟩♯ → ⊥₀) → ⊥₀) → ⟨ Q ⟩♯
stable = null→stable

byCases : ∀ {ℓ ℓz} (Q : Ω♯ (ℓ-suc ℓ)) (Z : Ω♯ ℓz) → (⟨ Q ⟩♯ → ⟨ Z ⟩♯) → (⟨ ¬̃ Q ⟩♯ → ⟨ Z ⟩♯) → ⟨ Z ⟩♯
byCases Q Z f g = stable Z λ nz → nz (g λ q → ⊥₀-rec (nz (f q)))

byCases≡ : ∀ {ℓ ℓy} {Y : Type ℓy} → Stable≡ Y → (Q : Ω♯ (ℓ-suc ℓ)) {x y : Y}
         → (⟨ Q ⟩♯ → x ≡ y) → (⟨ ¬̃ Q ⟩♯ → x ≡ y) → x ≡ y
byCases≡ st Q {x} {y} f g = st x y λ ne → ne (g λ q → ⊥₀-rec (ne (f q)))

rec¬¬ : ∀ {ℓ ℓx} {X : Type ℓx} (T : Ω♯ ℓ) → (X → ⟨ T ⟩♯) → ⟨ ¬¬♯ X ⟩♯ → ⟨ T ⟩♯
rec¬¬ T f nn = stable T λ nt → nn (rec₁ isProp⊥ λ x → nt (f x))

∣_∣¬¬ : ∀ {ℓx} {X : Type ℓx} → X → (∥ X ∥₁ → ⊥₀) → ⊥₀
∣ x ∣¬¬ k = k ∣ x ∣₁

map¬¬ : ∀ {ℓx ℓy} {X : Type ℓx} {Y : Type ℓy} → (X → Y) → ⟨ ¬¬♯ X ⟩♯ → (∥ Y ∥₁ → ⊥₀) → ⊥₀
map¬¬ f nn k = nn λ t → k (map₁ f t)

bind¬¬ : ∀ {ℓx ℓy} {X : Type ℓx} {Y : Type ℓy} → ⟨ ¬¬♯ X ⟩♯ → (X → ⟨ ¬¬♯ Y ⟩♯) → (∥ Y ∥₁ → ⊥₀) → ⊥₀
bind¬¬ nn f k = nn (rec₁ isProp⊥ λ x → f x k)

absurd¬¬ : ∀ {ℓx} {X : Type ℓx} → (X → ⊥₀) → ⟨ ¬¬♯ X ⟩♯ → ⊥₀
absurd¬¬ f nn = nn (rec₁ isProp⊥ f)

strong→weak : ∀ {ℓ ℓx} {X : Type ℓx} → ∥ X ∥♯[ ℓ ] → ⟨ ¬¬♯ X ⟩♯
strong→weak = ∥∥♯→¬¬
