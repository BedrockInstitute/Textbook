{-# OPTIONS --safe --cubical --guardedness #-}
-- I-1, bad: the implicit formula index of `lemma` is left to the unifier, and
-- the argument is stated at another spelling, `Spec₀ size`, that does not
-- show the evaluator. The evaluator `⟦_⟧₀` is constructor-headed (an atom
-- type or a product), so the unifier inverts it against the normal form of
-- `Spec₀ size`, node by node. Time and memory grow much faster than the
-- tree; at a few more levels the run exhausts the heap.
module Examples.I.I1Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Examples.Common.Formula using (Form; atom; _∧f_; conj)

data Atom : ℕ → Type where
  at : (k : ℕ) → Atom k

-- The evaluator of Examples/Common/Formula.agda at a fixed atom family.
⟦_⟧₀ : Form → Type
⟦ atom k ⟧₀  = Atom k
⟦ φ ∧f ψ ⟧₀ = ⟦ φ ⟧₀ × ⟦ ψ ⟧₀

Spec₀ : ℕ → Type
Spec₀ zero    = Atom 0
Spec₀ (suc n) = Spec₀ n × Spec₀ n

size : ℕ
size = 11

module _ (B : Type) (lemma : {φ : Form} → ⟦ φ ⟧₀ → B) where
  use : Spec₀ size → B
  use x = lemma x
