{-# OPTIONS --safe --cubical --guardedness #-}
-- E-8, good: the branch is a named helper whose payload type is written out.
module Examples.E.E8Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Examples.Common.Tree

Fam : Tree → Type
Fam leaf       = Unit
Fam (node l r) = Fam l × Fam r

size : ℕ
size = 16

module _ (B : Type) (isPropB : isProp B) (use : Fam (full size) → Fam (full size) → B) where
  elim : ∥ Fam (full size) ∥₁ → B
  elim h = PT.rec isPropB branch h
    where
    branch : Fam (full size) → B
    branch x = use x x
