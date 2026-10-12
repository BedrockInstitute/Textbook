{-# OPTIONS --safe --cubical --guardedness #-}
-- E-1, bad: a case split by `with` whose branches are written inline, so
-- their types are inferred from the goal. The goal names the concrete tree
-- `full size`, and abstracting the decision out of it normalizes the whole
-- goal, tree included.
module Examples.E.E1Bad where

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
  pick with dec (full size)
  ... | inl a = yes a
  ... | inr b = no b
