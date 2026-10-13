{-# OPTIONS --safe --cubical --guardedness #-}
-- I-6, opaque: the same implicit through an opaque proposition-valued
-- predicate. The opaque name does not reduce, so the unifier compares the
-- arguments of the two applications of `IsT` and solves the implicit.
module Examples.I.I6Opaque where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (hProp; isPropUnit)
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit
open import Examples.Common.Tree

opaque
  IsT : Tree → hProp ℓ-zero
  IsT t = Unit , isPropUnit

size : ℕ
size = 14

module _ (B : Type) (lemma : {A : Tree} → ⟨ IsT A ⟩ → B) where
  use : ⟨ IsT (full size) ⟩ → B
  use h = lemma h
