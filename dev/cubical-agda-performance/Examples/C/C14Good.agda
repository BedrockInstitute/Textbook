{-# OPTIONS --safe --cubical --guardedness #-}
-- C-14, good: the numerals are sealed in one opaque block together with their
-- defining equations; the consumer transports along the equations, one level
-- at a time, and no conversion unfolds a tower.
module Examples.C.C14Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Examples.Common.Hierarchy hiding (#_)

opaque
  #_ : ℕ → 𝕍
  # zero  = ∅
  # suc n = sucV (# n)

  #-zero : # zero ≡ ∅
  #-zero = refl

  #-suc : (n : ℕ) → # suc n ≡ sucV (# n)
  #-suc n = refl

module _ (P : 𝕍 → Type) where
  use : P (# 3) → P (sucV (sucV (sucV ∅)))
  use = subst P (#-suc 2 ∙ cong sucV (#-suc 1 ∙ cong sucV (#-suc 0 ∙ cong sucV #-zero)))
