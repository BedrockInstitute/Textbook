{-# OPTIONS --safe --cubical --guardedness #-}
-- M-3, bad: four proof bodies apply imported machinery (`cong`) at the
-- concrete heavy type `Fam (full size)`. Each body infers the machinery's
-- implicit arguments at that type, so each pays the cost again.
module Examples.M.M3Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 12

module _ (g h : Fam (full size) → Fam (full size)) (a b : Fam (full size)) (e : a ≡ b) where
  row₁ : g (h a) ≡ g (h b)
  row₁ = cong (λ p → g (h p)) e

  row₂ : h (g a) ≡ h (g b)
  row₂ = cong (λ p → h (g p)) e

  row₃ : g (g a) ≡ g (g b)
  row₃ = cong (λ p → g (g p)) e

  row₄ : h (h a) ≡ h (h b)
  row₄ = cong (λ p → h (h p)) e
