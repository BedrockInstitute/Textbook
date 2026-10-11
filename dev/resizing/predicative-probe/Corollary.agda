{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe 2 corollary.  The book's assumption ΩResizing (ℓ-suc ℓ) ℓ, through
-- V.Presentation.small, implies Ω¬¬-resizing at level ℓ.

open import Base.Prelude

module Corollary {ℓ : Level} where

open import Base.Impredicativity using ( ΩResizing )
open import LocallySmall {ℓ} using ( Ω₀ )
open import PresentationNeedsResizing {ℓ} using ( isEssSmall; two; smallMembers→Ω¬¬Resizing )

module _ (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where

  open import V.Presentation {ℓ} Ωr using ( small )

  Ωr→Ω¬¬Resizing : isEssSmall Ω₀
  Ωr→Ω¬¬Resizing = smallMembers→Ω¬¬Resizing (small two)
