{-# OPTIONS --safe --cubical --guardedness #-}
-- EXPECT: fail
-- C-30, bad: an ill-typed term whose mismatch sits at the last leaf. Agda
-- compares the two trees from the left and normalizes almost all of both
-- before it finds the difference, so the type error arrives only after the
-- whole conversion. Agda 2.8.0 reports
--   error: [UnequalTerms]
--   leaf != node leaf leaf of type Tree
module Examples.C.C30Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Examples.Common.Tree

-- The complete tree, except that the rightmost leaf is a node.
almost : ℕ → Tree
almost zero    = node leaf leaf
almost (suc n) = node (full′ n) (almost n)

size : ℕ
size = 18

module _ (P : Tree → Type) where
  wrong : P (full size) → P (almost size)
  wrong h = h
