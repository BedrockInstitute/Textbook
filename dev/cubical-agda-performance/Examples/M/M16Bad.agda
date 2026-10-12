{-# OPTIONS --safe --cubical --guardedness #-}
-- M-16, bad: the same small kit as a new module of its own. Its check re-pays
-- the loading of every import, which costs more than the kit.
module Examples.M.M16Bad where

open import Cubical.Foundations.Prelude
open import Examples.Common.Tree

module SmallKit {A : Type} {x y z : A} (p : x ≡ y) (q : y ≡ z) where
  k₁ : x ≡ z
  k₁ = p ∙ q

  k₂ : z ≡ x
  k₂ = sym k₁

  k₃ : x ≡ x
  k₃ = k₁ ∙ k₂
