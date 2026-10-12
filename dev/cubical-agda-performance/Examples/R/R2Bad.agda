{-# OPTIONS --safe --cubical --guardedness #-}
-- R-2, bad: a lemma about a bundle stated at the bundle's projections. The
-- consumer holds the bundle itself, so the statement at `(fst b , snd b)`
-- meets the statement at `b` and the two are compared up to eta.
module Examples.R.R2Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Examples.Common.Tree

size : ℕ
size = 18

Bundle : Type
Bundle = Σ Tree Fam

module _ (v : Fam (full size)) (Q : Bundle → Type) (q : (b : Bundle) → Q b) where
  big : Bundle
  big = full size , v

  lemma : (a : Tree) (x : Fam a) → Q (a , x)
  lemma a x = q (a , x)

  use : Q big
  use = lemma (fst big) (snd big)
