{-# OPTIONS --cubical --safe #-}
-- Example: the von Neumann rank defined by the fusion recursion ∈-rec,
-- rank x = ⋃_{y ∈ x} succ (rank y), with its defining equation.
open import Cubical.Foundations.Prelude
open import Resizing using (ΩResizing)

module AccFusionRank {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where

open import VB
open import VBExt
open import Constructions Ωr
open import AccFusionV

private V = V𝔅 ℓ

rankStep : (x : V) → ((y : V) → y ∈ₜ x → V) → V
rankStep x r = ⋃ᶠ ⟪ x ⟫ (λ s → succ (r (mem x s) (mem∈ x s)))

open ∈-Recursion {Y = λ _ → V} (λ _ → sheafV) rankStep

rank : V → V
rank = ∈-rec

rank-eq : (x : V) → rank x ≡ ⋃ᶠ ⟪ x ⟫ (λ s → succ (rank (mem x s)))
rank-eq = ∈-rec-eq
