{-# OPTIONS --safe --cubical --guardedness #-}
-- S-11, bad: a recursion over syntax is sealed. A consumer can no longer
-- compute it on a formula it builds, so every fact needs an exported equation
-- per constructor, and every new consumer needs more of them.
module Examples.S.S11Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Examples.Common.Formula

opaque
  atoms : Form → ℕ
  atoms (atom _)  = 1
  atoms (φ ∧f ψ) = atoms φ + atoms ψ

  atoms-atom : (k : ℕ) → atoms (atom k) ≡ 1
  atoms-atom k = refl

  atoms-∧ : (φ ψ : Form) → atoms (φ ∧f ψ) ≡ atoms φ + atoms ψ
  atoms-∧ φ ψ = refl

three : atoms ((atom 0 ∧f atom 1) ∧f atom 2) ≡ 3
three = atoms-∧ _ _
      ∙ cong₂ _+_ (atoms-∧ _ _ ∙ cong₂ _+_ (atoms-atom 0) (atoms-atom 1)) (atoms-atom 2)
