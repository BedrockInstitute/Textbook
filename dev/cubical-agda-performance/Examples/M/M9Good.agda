{-# OPTIONS --safe --cubical --guardedness #-}
-- M-9, good: the special case is the general lemma applied at the concrete
-- point. Nothing is copied.
module Examples.M.M9Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree
open import Examples.Common.Kit

size : ℕ
size = 16

special : full size ≡ full size
special = Kit.d₃ (full≡full′ size) (sym (full≡full′ size))
