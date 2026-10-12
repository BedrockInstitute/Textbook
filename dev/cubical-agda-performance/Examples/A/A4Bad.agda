{-# OPTIONS --safe --cubical --guardedness #-}
-- A-4, bad: three one-line definitions each restate a type whose elaboration
-- checks `refl` against `full size ≡ full′ size`. The bodies are trivial; the
-- cost is the three elaborations of the stated types.
module Examples.A.A4Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit
open import Examples.Common.Tree

size : ℕ
size = 18

alias₁ : Path (full size ≡ full′ size) refl (full≡full′ size) → Unit
alias₁ _ = tt

alias₂ : Path (full size ≡ full′ size) refl (full≡full′ size) → Unit
alias₂ _ = tt

alias₃ : Path (full size ≡ full′ size) refl (full≡full′ size) → Unit
alias₃ _ = tt
