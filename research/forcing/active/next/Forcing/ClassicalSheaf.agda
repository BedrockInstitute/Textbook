{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )

module Forcing.ClassicalSheaf {ℓ} (nr : NullResizing ℓ) where

open import Base.DoubleNegationSheaf
  using ( isSheaf; sepSheaf; Ω♯⁺; ⟨_⟩♯; recΩ; module Connectives )
open import Base.ResizedLEM using ( module Classical )
open Classical nr using ( excluded-middle; byCases )
open Connectives {ℓ} {ℓ-suc ℓ} using ( ¬̃_ )

byCases♯ : (Q Z : Ω♯⁺ ℓ) → (⟨ Q ⟩♯ → ⟨ Z ⟩♯) → (⟨ ¬̃ Q ⟩♯ → ⟨ Z ⟩♯) → ⟨ Z ⟩♯
byCases♯ Q Z f g = recΩ Z (⊎-rec f g) (excluded-middle Q)

stable♯ : (Q : Ω♯⁺ ℓ) → ((⟨ Q ⟩♯ → ⊥₀) → ⊥₀) → ⟨ Q ⟩♯
stable♯ Q nn = byCases♯ Q Q (λ q → q) λ nq → ⊥₀-rec (nn λ q → ⊥*-rec (nq q))

byCases≡ : ∀ {ℓy} {Y : Type ℓy} → isSet Y → isSheaf ℓ Y → (Q : Ω♯⁺ ℓ) {x y : Y}
         → (⟨ Q ⟩♯ → x ≡ y) → (⟨ ¬̃ Q ⟩♯ → x ≡ y) → x ≡ y
byCases≡ setY sY Q {x} {y} f g = byCases (Q .fst) ((x ≡ y) , setY x y) (λ P d h → sepSheaf sY P d x y h)
  f λ n → g λ q → ⊥₀-rec (n q)
