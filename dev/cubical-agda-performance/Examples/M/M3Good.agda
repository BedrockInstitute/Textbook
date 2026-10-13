{-# OPTIONS --safe --cubical --guardedness #-}
-- M-3, good: the same bodies in one generic module whose explicit parameters
-- are the type, the operations and the path. The bodies are checked once, at
-- an abstract type; the concrete arguments are checked once, at the
-- application, by position.
module Examples.M.M3Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 12

module Rows (A : Type) (g h : A → A) (a b : A) (e : a ≡ b) where
  row₁ : g (h a) ≡ g (h b)
  row₁ = cong (λ p → g (h p)) e

  row₂ : h (g a) ≡ h (g b)
  row₂ = cong (λ p → h (g p)) e

  row₃ : g (g a) ≡ g (g b)
  row₃ = cong (λ p → g (g p)) e

  row₄ : h (h a) ≡ h (h b)
  row₄ = cong (λ p → h (h p)) e

module _ (g h : Fam (full size) → Fam (full size)) (a b : Fam (full size)) (e : a ≡ b) where
  open Rows (Fam (full size)) g h a b e public
