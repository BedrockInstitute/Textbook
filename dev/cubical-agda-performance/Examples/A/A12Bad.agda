{-# OPTIONS --safe --cubical --guardedness #-}
-- A-12, bad: forty cheap definitions and one two-line definition that
-- carries almost all of the module's time. Run with --profile to see one row
-- dominate the per-definition profile.
module Examples.A.A12Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

cheap₁ : mirror (full 1) ≡ full 1
cheap₁ = refl

cheap₂ : mirror (full 2) ≡ full 2
cheap₂ = refl

cheap₃ : mirror (full 3) ≡ full 3
cheap₃ = refl

cheap₄ : mirror (full 4) ≡ full 4
cheap₄ = refl

cheap₅ : mirror (full 5) ≡ full 5
cheap₅ = refl

cheap₆ : mirror (full 0) ≡ full 0
cheap₆ = refl

cheap₇ : mirror (full 1) ≡ full 1
cheap₇ = refl

cheap₈ : mirror (full 2) ≡ full 2
cheap₈ = refl

cheap₉ : mirror (full 3) ≡ full 3
cheap₉ = refl

cheap₁₀ : mirror (full 4) ≡ full 4
cheap₁₀ = refl

cheap₁₁ : mirror (full 5) ≡ full 5
cheap₁₁ = refl

cheap₁₂ : mirror (full 0) ≡ full 0
cheap₁₂ = refl

cheap₁₃ : mirror (full 1) ≡ full 1
cheap₁₃ = refl

cheap₁₄ : mirror (full 2) ≡ full 2
cheap₁₄ = refl

cheap₁₅ : mirror (full 3) ≡ full 3
cheap₁₅ = refl

cheap₁₆ : mirror (full 4) ≡ full 4
cheap₁₆ = refl

cheap₁₇ : mirror (full 5) ≡ full 5
cheap₁₇ = refl

cheap₁₈ : mirror (full 0) ≡ full 0
cheap₁₈ = refl

cheap₁₉ : mirror (full 1) ≡ full 1
cheap₁₉ = refl

cheap₂₀ : mirror (full 2) ≡ full 2
cheap₂₀ = refl

hot : full size ≡ full′ size
hot = refl

cheap₂₁ : mirror (full′ 3) ≡ full′ 3
cheap₂₁ = refl

cheap₂₂ : mirror (full′ 4) ≡ full′ 4
cheap₂₂ = refl

cheap₂₃ : mirror (full′ 5) ≡ full′ 5
cheap₂₃ = refl

cheap₂₄ : mirror (full′ 0) ≡ full′ 0
cheap₂₄ = refl

cheap₂₅ : mirror (full′ 1) ≡ full′ 1
cheap₂₅ = refl

cheap₂₆ : mirror (full′ 2) ≡ full′ 2
cheap₂₆ = refl

cheap₂₇ : mirror (full′ 3) ≡ full′ 3
cheap₂₇ = refl

cheap₂₈ : mirror (full′ 4) ≡ full′ 4
cheap₂₈ = refl

cheap₂₉ : mirror (full′ 5) ≡ full′ 5
cheap₂₉ = refl

cheap₃₀ : mirror (full′ 0) ≡ full′ 0
cheap₃₀ = refl

cheap₃₁ : mirror (full′ 1) ≡ full′ 1
cheap₃₁ = refl

cheap₃₂ : mirror (full′ 2) ≡ full′ 2
cheap₃₂ = refl

cheap₃₃ : mirror (full′ 3) ≡ full′ 3
cheap₃₃ = refl

cheap₃₄ : mirror (full′ 4) ≡ full′ 4
cheap₃₄ = refl

cheap₃₅ : mirror (full′ 5) ≡ full′ 5
cheap₃₅ = refl

cheap₃₆ : mirror (full′ 0) ≡ full′ 0
cheap₃₆ = refl

cheap₃₇ : mirror (full′ 1) ≡ full′ 1
cheap₃₇ = refl

cheap₃₈ : mirror (full′ 2) ≡ full′ 2
cheap₃₈ = refl

cheap₃₉ : mirror (full′ 3) ≡ full′ 3
cheap₃₉ = refl

cheap₄₀ : mirror (full′ 4) ≡ full′ 4
cheap₄₀ = refl
