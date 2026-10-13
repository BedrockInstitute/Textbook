{-# OPTIONS --safe --cubical --guardedness #-}
-- M-4, bad: the steps of a walk are functions of the tree. Each call at the
-- site passes the concrete tree and a value stated at the other spelling, so
-- each call compares the two spellings of the presentation again.
module Examples.M.M4Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Examples.Common.Tree

size : ℕ
size = 16

step₁ : (t : Tree) → Fam t → Fam t × Fam t
step₁ t x = x , x

step₂ : (t : Tree) → Fam t → Fam (node t t)
step₂ t x = x , x

step₃ : (t : Tree) → Fam t → Fam t
step₃ t x = x

step₄ : (t : Tree) → Fam t → Fam (node t leaf)
step₄ t x = x , _

module Site (x : Fam (full′ size)) where
  out₁ : Fam (full size) × Fam (full size)
  out₁ = step₁ (full size) x

  out₂ : Fam (node (full size) (full size))
  out₂ = step₂ (full size) x

  out₃ : Fam (full size)
  out₃ = step₃ (full size) x

  out₄ : Fam (node (full size) leaf)
  out₄ = step₄ (full size) x
