{-# OPTIONS --safe --cubical --guardedness #-}
-- M-4, good: the walk is a module over an abstract tree and value. The site
-- instantiates it once; the application compares the two spellings once, and
-- the steps are then used at their instantiated types.
module Examples.M.M4Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Examples.Common.Tree

size : ℕ
size = 16

module Walk (t : Tree) (x : Fam t) where
  step₁ : Fam t × Fam t
  step₁ = x , x

  step₂ : Fam (node t t)
  step₂ = x , x

  step₃ : Fam t
  step₃ = x

  step₄ : Fam (node t leaf)
  step₄ = x , _

module Site (x : Fam (full′ size)) where
  open Walk (full size) x

  out₁ : Fam (full size) × Fam (full size)
  out₁ = step₁

  out₂ : Fam (node (full size) (full size))
  out₂ = step₂

  out₃ : Fam (full size)
  out₃ = step₃

  out₄ : Fam (node (full size) leaf)
  out₄ = step₄
