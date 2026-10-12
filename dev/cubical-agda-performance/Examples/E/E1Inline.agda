{-# OPTIONS --safe --cubical --guardedness #-}
-- E-1, inline: inline branches passed to the non-dependent eliminator at a
-- goal that the context fixes. The eliminator's result type is solved from
-- the goal, and each branch is checked against it without a metavariable.
module Examples.E.E1Inline where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sum as Sum using (_⊎_; inl; inr)
open import Examples.Common.Tree

size : ℕ
size = 16

module _ (A B : Type) (dec : Tree → A ⊎ B) (G : Tree → Type)
         (yes : A → G (full size)) (no : B → G (full size)) where
  pick : G (full size)
  pick = Sum.rec (λ a → yes a) (λ b → no b) (dec (full size))
