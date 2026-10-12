{-# OPTIONS --safe --cubical --guardedness #-}
-- C-9, good: the lemma is stated at a variable `x` with its defining equation
-- as a hypothesis, proved from a lemma at a variable tree, and instantiated by
-- applying it to `refl` at the one call site.
module Examples.C.C9Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

mm : (t : Tree) → mirror (mirror t) ≡ t
mm leaf       = refl
mm (node l r) = cong₂ node (mm l) (mm r)

module _ (P : Tree → Type) where
  lemma : (x : Tree) → x ≡ mirror (mirror (full size)) → P (full size) → P x
  lemma x e h = subst P (sym (mm (full size)) ∙ sym e) h

  use : P (full size) → P (mirror (mirror (full size)))
  use = lemma (mirror (mirror (full size))) refl
