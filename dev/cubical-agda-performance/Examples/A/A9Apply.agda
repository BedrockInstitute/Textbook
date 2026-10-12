{-# OPTIONS --safe --cubical --guardedness #-}
-- A-9, fourth form: the metavariable of `A9Occurs` solved in the argument of a
-- module application, which belongs to no definition. --profile=internal shows
-- the same Typing.OccursCheck time; --profile=definitions bills it to
-- Miscellaneous.
module Examples.A.A9Apply where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Examples.Common.Tree

size : ℕ
size = 16

-- Copies a tree and carries an argument that it never uses.
carry : Tree → Tree → Tree
carry leaf       u = leaf
carry (node l r) u = node (carry l u) (carry r u)

module Uses (s : Σ Tree (λ t → (u : Tree) → t ≡ carry (full size) u)) where

module Applied = Uses (_ , λ u → refl)
