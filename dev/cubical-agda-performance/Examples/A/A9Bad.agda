{-# OPTIONS --safe --cubical --guardedness #-}
-- A-9, bad: the expensive conversion sits in the type of a module parameter,
-- which belongs to no definition. --profile=definitions bills its time to the
-- Miscellaneous row; --profile=internal shows it as bare Typing, not as
-- Typing.TypeSig.
module Examples.A.A9Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit
open import Examples.Common.Tree

size : ℕ
size = 18

module _ (h : Path (full size ≡ full′ size) refl (full≡full′ size)) where
  inTelescope : Unit
  inTelescope = tt
