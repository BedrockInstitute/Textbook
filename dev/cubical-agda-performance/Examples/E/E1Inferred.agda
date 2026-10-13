{-# OPTIONS --safe --cubical --guardedness #-}
-- EXPECT: fail
-- E-1, inferred: the same eliminator with inline branches and its motive left
-- to inference. The motive is applied to a scrutinee that is not a variable,
-- so no constraint determines it, and Agda 2.8.0 reports
--   error: [UnsolvedMetaVariables]
--   Unsolved metas at the following locations: ...
-- An unsolved branch type is a metavariable; a written motive removes it.
module Examples.E.E1Inferred where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sum as Sum using (_⊎_; inl; inr)
open import Examples.Common.Tree

size : ℕ
size = 16

module _ (A B : Type) (dec : Tree → A ⊎ B) (G : A ⊎ B → Tree → Type)
         (yes : (a : A) → G (inl a) (full size))
         (no : (b : B) → G (inr b) (full size)) where
  pick : G (dec (full size)) (full size)
  pick = Sum.elim (λ a → yes a) (λ b → no b) (dec (full size))
