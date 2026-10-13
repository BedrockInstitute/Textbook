{-# OPTIONS --safe --cubical --guardedness #-}
-- C-8, good: the two factors are consumed one at a time; no composite type is
-- written.
module Examples.C.C8Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

mm : (t : Tree) → mirror (mirror t) ≡ t
mm leaf       = refl
mm (node l r) = cong₂ node (mm l) (mm r)

module _ (P : Tree → Type) where
  use : P (mirror (mirror (full size))) → P (full′ size)
  use x = subst P (full≡full′ size) (subst P (mm (full size)) x)
