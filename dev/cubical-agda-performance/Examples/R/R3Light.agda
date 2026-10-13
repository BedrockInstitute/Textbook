{-# OPTIONS --safe --cubical --guardedness #-}
-- R-3, light family: a collection of 16 hypotheses, each an equation stated
-- at the values' own type `Fam (full′ size)`. A field elaborates without a
-- conversion, so four times as many fields cost less than the heavy family.
module Examples.R.R3Light where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Examples.Common.Tree

size : ℕ
size = 16

module _ (v w : Fam (full′ size)) where
  Hyps : Type
  Hyps =
    (_≡_ {A = Fam (full′ size)} v w) ×
    (_≡_ {A = Fam (full′ size)} v w) ×
    (_≡_ {A = Fam (full′ size)} v w) ×
    (_≡_ {A = Fam (full′ size)} v w) ×
    (_≡_ {A = Fam (full′ size)} v w) ×
    (_≡_ {A = Fam (full′ size)} v w) ×
    (_≡_ {A = Fam (full′ size)} v w) ×
    (_≡_ {A = Fam (full′ size)} v w) ×
    (_≡_ {A = Fam (full′ size)} v w) ×
    (_≡_ {A = Fam (full′ size)} v w) ×
    (_≡_ {A = Fam (full′ size)} v w) ×
    (_≡_ {A = Fam (full′ size)} v w) ×
    (_≡_ {A = Fam (full′ size)} v w) ×
    (_≡_ {A = Fam (full′ size)} v w) ×
    (_≡_ {A = Fam (full′ size)} v w) ×
    (_≡_ {A = Fam (full′ size)} v w)
