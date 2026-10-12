{-# OPTIONS --safe --cubical --guardedness #-}
-- S-9, good: the layer is a sealed alias with a read lemma. A conversion
-- between the two towers compares the stuck layers argument by argument and
-- meets the inner comparison once. (The inner comparison itself is still the
-- spelling mismatch of A-1; this example isolates the factor from the layers.)
module Examples.S.S9Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

opaque
  grow : Tree → Tree
  grow t = node t t

  grow-def : (t : Tree) → grow t ≡ node t t
  grow-def t = refl

grow⁴ : Tree → Tree
grow⁴ t = grow (grow (grow (grow t)))

size : ℕ
size = 14

module _ (P : Tree → Type) (h : P (grow⁴ (full size))) where
  use : P (grow⁴ (full′ size))
  use = h
