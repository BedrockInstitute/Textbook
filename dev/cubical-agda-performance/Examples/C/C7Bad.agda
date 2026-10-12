{-# OPTIONS --safe --cubical --guardedness #-}
-- C-7, bad: a constructed term is exported with a hand-spelled type. The term
-- has the type `P (full size)`; the ascription spells it `P (full′ size)`, so
-- the checker compares the two spellings node by node.
module Examples.C.C7Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

module _ (P : Tree → Type) (construct : (t : Tree) → P t) where
  conv₀ : P (full′ size)
  conv₀ = construct (full size)
