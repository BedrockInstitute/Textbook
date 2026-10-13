{-# OPTIONS --safe --cubical --guardedness #-}
-- E-1, good: each branch is a named function with its conclusion type
-- written out, passed to the eliminator with its motive written out. Nothing
-- is abstracted out of the goal and nothing is left to inference.
module Examples.E.E1Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sum as Sum using (_⊎_; inl; inr)
open import Examples.Common.Tree

size : ℕ
size = 16

module _ (A B : Type) (dec : Tree → A ⊎ B) (G : A ⊎ B → Tree → Type)
         (yes : (a : A) → G (inl a) (full size))
         (no : (b : B) → G (inr b) (full size)) where
  caseL : (a : A) → G (inl a) (full size)
  caseL a = yes a

  caseR : (b : B) → G (inr b) (full size)
  caseR b = no b

  pick : G (dec (full size)) (full size)
  pick = Sum.elim {C = λ d → G d (full size)} caseL caseR (dec (full size))
