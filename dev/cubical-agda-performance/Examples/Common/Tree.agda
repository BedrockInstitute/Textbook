{-# OPTIONS --safe --cubical --guardedness #-}
-- A plain inductive type whose closed terms are cheap to write and expensive to
-- compare. `full n` and `full′ n` are two spellings of the complete binary tree
-- of depth n. Their normal forms have 2^n leaves, and a conversion between the
-- two spellings visits every node, because Agda shares no work between the two
-- identical subtrees. The depth n is the size parameter of most examples.
module Examples.Common.Tree where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit)

data Tree : Type where
  leaf : Tree
  node : Tree → Tree → Tree

full : ℕ → Tree
full zero    = leaf
full (suc n) = node (full n) (full n)

full′ : ℕ → Tree
full′ zero    = leaf
full′ (suc n) = node (full′ n) (full′ n)

-- The two spellings agree, by induction at a variable depth. This proof never
-- normalizes a tree, whatever depth it is later applied to.
full≡full′ : (n : ℕ) → full n ≡ full′ n
full≡full′ zero    = refl
full≡full′ (suc n) = cong₂ node (full≡full′ n) (full≡full′ n)

-- A function that walks a whole tree.
mirror : Tree → Tree
mirror leaf       = leaf
mirror (node l r) = node (mirror r) (mirror l)

-- Number of leaves, in unary arithmetic.
leaves : Tree → ℕ
leaves leaf       = 1
leaves (node l r) = leaves l + leaves r

-- A computing family: a nested product with one factor per leaf. `Fam (full n)`
-- normalizes to a product with 2^n factors, so it is a heavy type wherever it
-- is normalized, while its weak head normal form is one product.
Fam : Tree → Type
Fam leaf       = Unit
Fam (node l r) = Fam l × Fam r
