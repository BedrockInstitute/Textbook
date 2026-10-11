{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Extraction {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import Base.DoubleNegationSheaf
  using ( isNull; isSheaf; sepSheaf; isSheafHProp♯; ⟨_⟩♯; ∥_∥♯[_]; recΩ; extract )
open import FOL.ZFModel 𝒮 using ( IsSetOf; isPropIsSetOf; SetOf; Extensionality; setOf-unique )
open ZFStructure 𝒮 using ( S; isSetS; _≈ˢ_ )

rec≡ : ((x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y) → ((x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
     → ∀ {ℓx} {X : Type ℓx} {x y : S} → (X → x ≡ y) → ∥ X ∥♯[ ℓ ] → x ≡ y
rec≡ reflect realize {x = x} {y} f t = reflect x y (recΩ (x ≈ˢ y) (λ v → realize x y (f v)) t)

null≡ : ((x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y) → ((x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
      → (x y : S) → isNull ℓ ((x ≡ y) , isSetS x y)
null≡ reflect realize x y P d f = reflect x y ((x ≈ˢ y) .snd P d λ p → realize x y (f p))

opaque
  uniquely : isSheaf ℓ S → Extensionality → (Q : S → Ω♯⁺ ℓ) → ∥ SetOf Q ∥♯[ ℓ ] → isContr (SetOf Q)
  uniquely sheafS ext Q h = setOf-unique ext Q (extract sheafS φ nφ unique h)
    where
    φ : S → hProp (ℓ-suc (ℓ-suc ℓ))
    φ b = IsSetOf Q b , isPropIsSetOf Q b
    nφ : (b : S) → isNull ℓ (φ b)
    nφ b P d f x = sepSheaf (isSheafHProp♯ {ℓ} {ℓ-suc ℓ}) P d _ _ λ p → f p x
    unique : (b b′ : S) → ⟨ φ b ⟩ → ⟨ φ b′ ⟩ → b ≡ b′
    unique b b′ sp sp′ = ext λ x → sp x ∙ sym (sp′ x)
