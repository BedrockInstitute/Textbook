{-# OPTIONS --safe --cubical --guardedness #-}
-- R-3, heavy family: a collection of 4 hypotheses, each an equation stated at
-- `Fam (full size)` between two values of `Fam (full′ size)`. Each field
-- converts the two spellings of the family once, so each field costs a
-- conversion over 2^size leaves.
module Examples.R.R3Heavy where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Examples.Common.Tree

size : ℕ
size = 16

module _ (v w : Fam (full′ size)) where
  Hyps : Type
  Hyps =
    (_≡_ {A = Fam (full size)} v w) ×
    (_≡_ {A = Fam (full size)} v w) ×
    (_≡_ {A = Fam (full size)} v w) ×
    (_≡_ {A = Fam (full size)} v w)
