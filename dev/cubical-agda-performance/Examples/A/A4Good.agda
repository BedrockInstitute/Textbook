{-# OPTIONS --safe --cubical --guardedness #-}
-- A-4, good: the type is elaborated once, under a name, and the definitions
-- mention the name. The single elaboration is still paid once.
module Examples.A.A4Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit
open import Examples.Common.Tree

size : ℕ
size = 18

Stated : Type
Stated = Path (full size ≡ full′ size) refl (full≡full′ size)

alias₁ : Stated → Unit
alias₁ _ = tt

alias₂ : Stated → Unit
alias₂ _ = tt

alias₃ : Stated → Unit
alias₃ _ = tt
