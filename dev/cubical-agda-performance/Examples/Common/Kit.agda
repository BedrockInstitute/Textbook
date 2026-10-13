{-# OPTIONS --safe --cubical --guardedness #-}
-- A generic module of 24 small path lemmas over three points and two paths.
-- Applying it with `module K = Kit p q` copies all 24 definitions at the
-- substituted types; projecting with `Kit.d₃ p q` copies nothing.
module Examples.Common.Kit where

open import Cubical.Foundations.Prelude

module Kit {A : Type} {x y z : A} (p : x ≡ y) (q : y ≡ z) where
  d₁ : x ≡ z
  d₁ = p ∙ q

  d₂ : z ≡ x
  d₂ = sym d₁

  d₃ : x ≡ x
  d₃ = d₁ ∙ d₂

  d₄ : z ≡ z
  d₄ = d₂ ∙ d₁

  d₅ : x ≡ x
  d₅ = p ∙ sym p

  d₆ : z ≡ z
  d₆ = sym q ∙ q

  d₇ : x ≡ x
  d₇ = d₅ ∙ d₅

  d₈ : z ≡ z
  d₈ = d₆ ∙ d₆

  d₉ : x ≡ x
  d₉ = d₇ ∙ d₅

  d₁₀ : z ≡ z
  d₁₀ = d₈ ∙ d₆

  d₁₁ : x ≡ x
  d₁₁ = d₉ ∙ d₅

  d₁₂ : z ≡ z
  d₁₂ = d₁₀ ∙ d₆

  d₁₃ : x ≡ x
  d₁₃ = d₁₁ ∙ d₅

  d₁₄ : z ≡ z
  d₁₄ = d₁₂ ∙ d₆

  d₁₅ : x ≡ x
  d₁₅ = d₁₃ ∙ d₅

  d₁₆ : z ≡ z
  d₁₆ = d₁₄ ∙ d₆

  d₁₇ : x ≡ x
  d₁₇ = d₁₅ ∙ d₅

  d₁₈ : z ≡ z
  d₁₈ = d₁₆ ∙ d₆

  d₁₉ : x ≡ x
  d₁₉ = d₁₇ ∙ d₅

  d₂₀ : z ≡ z
  d₂₀ = d₁₈ ∙ d₆

  d₂₁ : x ≡ x
  d₂₁ = d₁₉ ∙ d₅

  d₂₂ : z ≡ z
  d₂₂ = d₂₀ ∙ d₆

  d₂₃ : x ≡ x
  d₂₃ = d₂₁ ∙ d₅

  d₂₄ : z ≡ z
  d₂₄ = d₂₂ ∙ d₆
