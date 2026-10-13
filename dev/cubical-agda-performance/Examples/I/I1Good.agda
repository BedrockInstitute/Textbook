{-# OPTIONS --safe --cubical --guardedness #-}
-- I-1, good: the index is passed explicitly and the argument is stated at the
-- lemma's own head, so the unifier compares the arguments of `⟦_⟧₀` and never
-- inverts it. (Passing the index while keeping the argument at `Spec₀ size`
-- would still convert the two spellings; see A-3.)
module Examples.I.I1Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Examples.Common.Formula using (Form; atom; _∧f_; conj)

data Atom : ℕ → Type where
  at : (k : ℕ) → Atom k

⟦_⟧₀ : Form → Type
⟦ atom k ⟧₀  = Atom k
⟦ φ ∧f ψ ⟧₀ = ⟦ φ ⟧₀ × ⟦ ψ ⟧₀

size : ℕ
size = 11

module _ (B : Type) (lemma : {φ : Form} → ⟦ φ ⟧₀ → B) where
  use : ⟦ conj size ⟧₀ → B
  use x = lemma {φ = conj size} x
