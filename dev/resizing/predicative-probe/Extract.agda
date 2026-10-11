{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe 1b (positive, no resizing).
-- Unique existence under the sheaf existential can be extracted into any sheaf
-- without Resizing.  Base.InternalClassical.Classical.extract takes a Resizing
-- parameter; this shows that the sheaf-existential version does not need it.
-- (What does need resizing is the passage ¬¬ → ∥_∥♯, i.e. Classical.¬¬→∥∥♯.)

open import Base.Prelude

module Extract {ℓ : Level} where

open import Base.DoubleNegationSheaf
  using ( isNull; isSheaf; isSheaf→null; isSheafΣnull; ∥_∥♯[_]; rec♯ )

extract♯ : ∀ {ℓy ℓp} {Y : Type ℓy} → isSheaf ℓ Y
         → (φ : Y → hProp ℓp) → ((y : Y) → isNull ℓ (φ y))
         → ((y y' : Y) → ⟨ φ y ⟩ → ⟨ φ y' ⟩ → y ≡ y')
         → ∥ Σ[ y ∶ Y ] ⟨ φ y ⟩ ∥♯[ ℓ ] → Σ[ y ∶ Y ] ⟨ φ y ⟩
extract♯ {Y = Y} sY φ nφ u = rec♯ D (isSheaf→null D (isSheafΣnull sY φ nφ)) (λ s → s)
  where
  D : hProp _
  D = (Σ[ y ∶ Y ] ⟨ φ y ⟩)
    , λ s t → Σ≡Prop (λ y → ⟨ φ y ⟩isProp) (u (s .fst) (t .fst) (s .snd) (t .snd))
