{-# OPTIONS --safe --cubical --guardedness #-}
-- C-8, bad: the composite of two equations is written as one goal and consumed
-- by one substitution. Checking it against the written composite type compares
-- the composed endpoints.
module Examples.C.C8Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

mm : (t : Tree) → mirror (mirror t) ≡ t
mm leaf       = refl
mm (node l r) = cong₂ node (mm l) (mm r)

module _ (P : Tree → Type) where
  composite : mirror (mirror (full size)) ≡ full′ size
  composite = mm (full size) ∙ full≡full′ size

  use : P (mirror (mirror (full size))) → P (full′ size)
  use = subst P composite
