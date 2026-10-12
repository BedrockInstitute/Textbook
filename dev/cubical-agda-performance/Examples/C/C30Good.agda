{-# OPTIONS --safe --cubical --guardedness #-}
-- C-30, good: the statement restated so that it holds, and proved by the lemma
-- at a variable depth; the module checks at once.
module Examples.C.C30Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Examples.Common.Tree

size : ℕ
size = 18

module _ (P : Tree → Type) where
  right : P (full size) → P (full′ size)
  right = subst P (full≡full′ size)
