{-# OPTIONS --safe --cubical --guardedness #-}
-- S-11, good: the recursion over syntax stays transparent, and a consumer
-- computes it on the formula it builds. Seal the heavy values such a walk
-- produces or reads (S-3), not the walk.
module Examples.S.S11Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Examples.Common.Formula

atoms : Form → ℕ
atoms (atom _)  = 1
atoms (φ ∧f ψ) = atoms φ + atoms ψ

three : atoms ((atom 0 ∧f atom 1) ∧f atom 2) ≡ 3
three = refl
