{-# OPTIONS --safe --cubical --guardedness #-}
-- R-2, good: the lemma quantifies over the bundle and projects inside its
-- proof, so the consumer applies it to the bundle it holds.
module Examples.R.R2Good where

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

  lemma : (b : Bundle) → Q b
  lemma b = q b

  use : Q big
  use = lemma big
