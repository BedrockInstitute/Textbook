{-# OPTIONS --safe --cubical --guardedness #-}
-- E-7, good: the proof splits the argument into constructors, so both
-- definitions reduce in each clause and the sides become syntactically equal.
module Examples.E.E7Good where

open import Cubical.Foundations.Prelude
open import Examples.Common.Tree

swap : Tree → Tree
swap leaf       = leaf
swap (node l r) = node r l

swap′ : Tree → Tree
swap′ = λ { leaf → leaf ; (node l r) → node r l }

same : (t : Tree) → swap t ≡ swap′ t
same leaf       = refl
same (node l r) = refl
