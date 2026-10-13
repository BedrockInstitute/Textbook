{-# OPTIONS --safe --cubical --guardedness #-}
-- EXPECT: fail
-- I-6, bad: the implicit of an auxiliary lemma must be solved through a
-- defined predicate. `IsT A` reduces to `Unit` whatever `A` is, so the
-- constraint does not determine the implicit. Agda 2.8.0 reports
--   error: [UnsolvedMetaVariables]
--   Unsolved metas at the following locations: ... (the application of lemma)
module Examples.I.I6Bad where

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
  use h = lemma h
