{-# OPTIONS --safe --cubical --guardedness #-}
-- EXPECT: fail
-- E-7, bad: a function defined by clauses and an identical pattern lambda are
-- two different definitions. At a variable argument neither reduces, so they
-- are compared as different heads, and Agda 2.8.0 reports
--   error: [UnequalTerms]
--   swap t != (λ { leaf → leaf ; (node l r) → node r l }) t of type Tree
-- The failure is fast; it is a correctness trap, not a cost.
module Examples.E.E7Bad where

open import Cubical.Foundations.Prelude
open import Examples.Common.Tree

swap : Tree → Tree
swap leaf       = leaf
swap (node l r) = node r l

swap′ : Tree → Tree
swap′ = λ { leaf → leaf ; (node l r) → node r l }

same : (t : Tree) → swap t ≡ swap′ t
same t = refl
