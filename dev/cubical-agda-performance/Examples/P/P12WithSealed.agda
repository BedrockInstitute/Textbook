{-# OPTIONS --safe --cubical --guardedness #-}
-- P-12, with: a `with` on a member of a set, at a goal that names the member
-- type only through the opaque name `Member`. The generalization step cannot
-- unfold the name, so it normalizes nothing heavy (E-2). The same `with` at
-- the transparent goal `Pres y`, even for a variable set `y`, did not finish.
module Examples.P.P12WithSealed where

open import Cubical.Foundations.Prelude
open import Examples.Common.Hierarchy

opaque
  Member : 𝕍 → Type
  Member = Pres

keepAt : (y : 𝕍) → Member y → Member y
keepAt y m with m
... | m′ = m′
