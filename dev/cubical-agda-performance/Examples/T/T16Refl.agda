{-# OPTIONS --safe --cubical --guardedness #-}
-- T-16, a macro that writes the bad proof of A-1: `byRefl` fills the goal
-- `full size ≡ full′ size` with `refl`. The macro is cheap; the term it emits
-- is checked like a hand-written one, so the module costs what
-- `Examples.A.A1Bad` costs.
module Examples.T.T16Refl where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Agda.Builtin.List using ([])
open import Agda.Builtin.Unit using (⊤)
import Agda.Builtin.Reflection as R
open import Examples.Common.Tree

size : ℕ
size = 18

macro
  byRefl : R.Term → R.TC ⊤
  byRefl hole = R.unify hole (R.def (quote refl) [])

agree : full size ≡ full′ size
agree = byRefl
