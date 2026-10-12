{-# OPTIONS --safe --cubical --guardedness #-}
-- EXPECT: fail
-- I-1, blocked: the evaluator of Examples/Common/Formula.agda at a variable
-- environment. Its atom clause is headed by the environment, so it cannot be
-- inverted, and the constraint is blocked on the index. Agda 2.8.0 reports
--   error: [UnsolvedConstraints]
--   Failed to solve the following constraints:
--     Σ (Spec 10 ρ) (λ _ → Spec 10 ρ) =< ⟦ _φ_7 ⟧ ρ (blocked on _φ_7)
-- The failure is fast here; I1Bad shows the inversion that a constructor-headed
-- evaluator allows instead.
module Examples.I.I1Blocked where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Examples.Common.Formula

size : ℕ
size = 11

module _ (ρ : ℕ → Type) (B : Type) (lemma : {φ : Form} → ⟦ φ ⟧ ρ → B) where
  use : Spec size ρ → B
  use x = lemma x
