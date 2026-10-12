{-# OPTIONS --safe --cubical --guardedness #-}
-- A-9, third form: a metavariable solved inside a definition's body. The first
-- component `_` is created where `u` is not in scope; `refl` asks to solve it
-- with `carry (full size) u`. The occurs check finds `u` and normalizes the
-- whole tree to remove it. --profile=internal shows the time as
-- Typing.OccursCheck; --profile=definitions bills it to `solved`, because the
-- two profile kinds never bill to the same run's accounts.
module Examples.A.A9Occurs where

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

solved : Σ Tree (λ t → (u : Tree) → t ≡ carry (full size) u)
solved = _ , λ u → refl
