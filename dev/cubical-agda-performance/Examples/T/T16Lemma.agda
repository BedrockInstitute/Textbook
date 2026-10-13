{-# OPTIONS --safe --cubical --guardedness #-}
-- T-16, a macro that writes the good proof of A-1: `byLemma` fills the goal
-- `full size ≡ full′ size` with `full≡full′ size`. It costs what the
-- hand-written `Examples.A.A1Good` costs: a macro changes the lines that are
-- written, not the term that is checked.
module Examples.T.T16Lemma where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Unit using (⊤)
import Agda.Builtin.Reflection as R
open import Cubical.Reflection.Base using (varg)
open import Examples.Common.Tree

size : ℕ
size = 18

macro
  byLemma : R.Term → R.TC ⊤
  byLemma hole = R.unify hole (R.def (quote full≡full′) (varg (R.def (quote size) []) ∷ []))

agree : full size ≡ full′ size
agree = byLemma
