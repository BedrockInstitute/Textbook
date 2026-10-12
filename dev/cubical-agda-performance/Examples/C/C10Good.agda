{-# OPTIONS --safe --cubical --guardedness #-}
-- C-10, good: the statements are made in a module over a variable stage `s`,
-- where `Pres s` is stuck, and the module is instantiated once, at the
-- spelling of the stage that the fact already has. No member type of a
-- constructed stage appears in a compared type.
module Examples.C.C10Good where

open import Cubical.Foundations.Prelude
open import Examples.Common.Hierarchy

module Stage (s : 𝕍) (P : Type → Type) (h : P (Pres s)) where
  claim : P (Pres s)
  claim = h

module _ (x : 𝕍) (P : Type → Type) (h : P (Pres (iter 3 sucV x))) where
  open Stage (iter 3 sucV x) P h
