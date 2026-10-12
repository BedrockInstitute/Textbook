{-# OPTIONS --safe --cubical --guardedness #-}
-- C-18, good: the extensionality position holds the equation proved at a
-- variable depth, so nothing is compared at the concrete tree.
module Examples.C.C18Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

pointwise : (λ (_ : ℕ) → full size) ≡ (λ _ → full′ size)
pointwise = funExt (λ _ → full≡full′ size)
