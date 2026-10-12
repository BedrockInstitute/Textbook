{-# OPTIONS --safe --cubical --guardedness #-}
-- P-5, bad: a consumer at the concrete site `full′ size` builds its reading by
-- transport along `full≡full′ size` in the computing family `Fam`: one `subst`,
-- alone in the module, written as a function (eta-contracted) with the
-- endpoints of the equation left to inference. Agda solves them by inverting
-- the constructor-headed `Fam` through the concrete tree (I-1). Applied to an
-- argument, the same `subst` costs nothing (`P5Applied`).
module Examples.P.P5Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 8

there : Fam (full size) → Fam (full′ size)
there = subst Fam (full≡full′ size)
