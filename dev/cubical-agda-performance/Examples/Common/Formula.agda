{-# OPTIONS --safe --cubical --guardedness #-}
-- A small object language with an evaluator. `conj n` is a built syntax tree:
-- a balanced conjunction of depth n with 2^n atoms. `Spec n` is a second,
-- independently written type with the same normal form as `⟦ conj n ⟧`, the
-- way a consumer would state what a formula says. Converting between the two
-- at a concrete depth unfolds both, node by node.
module Examples.Common.Formula where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma

data Form : Type where
  atom : ℕ → Form
  _∧f_ : Form → Form → Form

⟦_⟧ : Form → (ℕ → Type) → Type
⟦ atom k ⟧  ρ = ρ k
⟦ φ ∧f ψ ⟧ ρ = ⟦ φ ⟧ ρ × ⟦ ψ ⟧ ρ

conj : ℕ → Form
conj zero    = atom 0
conj (suc n) = conj n ∧f conj n

Spec : ℕ → (ℕ → Type) → Type
Spec zero    ρ = ρ 0
Spec (suc n) ρ = Spec n ρ × Spec n ρ
