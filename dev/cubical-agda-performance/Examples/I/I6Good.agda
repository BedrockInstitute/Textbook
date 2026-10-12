{-# OPTIONS --safe --cubical --guardedness #-}
-- I-6, good: the auxiliary proof is named once, with its implicit spelled.
module Examples.I.I6Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit
open import Examples.Common.Tree

IsT : Tree → Type
IsT t = Unit

size : ℕ
size = 14

module _ (B : Type) (lemma : {A : Tree} → IsT A → B) where
  use : IsT (full size) → B
  use h = lemma {A = full size} h
