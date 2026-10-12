{-# OPTIONS --safe --cubical --guardedness #-}
-- C-7, good: the same term exported without an ascription. Agda infers
-- `P (full size)`, and consumers read that type instead of restating it.
module Examples.C.C7Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

module _ (P : Tree → Type) (construct : (t : Tree) → P t) where
  conv₀ = construct (full size)
