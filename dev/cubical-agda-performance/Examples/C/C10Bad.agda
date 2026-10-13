{-# OPTIONS --safe --cubical --guardedness #-}
-- C-10, bad: a statement names the transparent presentation `Pres` at a
-- constructed stage, `sucV (sucV (sucV x))`, while the fact it receives names
-- the same stage as an iterate. Checking the statement compares the two member
-- types, which unfold into nested quotients level by level.
module Examples.C.C10Bad where

open import Cubical.Foundations.Prelude
open import Examples.Common.Hierarchy

module _ (x : 𝕍) (P : Type → Type) (h : P (Pres (iter 3 sucV x))) where
  claim : P (Pres (sucV (sucV (sucV x))))
  claim = h
