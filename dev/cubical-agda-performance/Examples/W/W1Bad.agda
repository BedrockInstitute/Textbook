{-# OPTIONS --safe --cubical --guardedness #-}
-- EXPECT: fail
-- W-1, bad: one recursion on two accessibility proofs, lexicographically. The
-- outer call reads the smaller proof back from an at-pattern alias with the
-- library's `access` instead of from the matched constructor. The alias is
-- reconstructed as `acc rm`, and the termination checker does not reduce the
-- projection, so it does not see the result as smaller. Agda 2.8.0 reports
--   error: [TerminationIssue]
--   Termination checking failed for the following functions:
--     _.f
--   Problematic calls:
--     f m′ n′ (access (acc rm) m′ p) (<-wellfounded n′)
module Examples.W.W1Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Induction.WellFounded

module _ (P : ℕ → ℕ → Type)
         (step : (m n : ℕ) → ((m′ : ℕ) → m′ < m → (n′ : ℕ) → P m′ n′)
                           → ((n′ : ℕ) → n′ < n → P m n′) → P m n) where
  f : (m n : ℕ) → Acc _<_ m → Acc _<_ n → P m n
  f m n am@(acc rm) (acc rn) =
    step m n (λ m′ p n′ → f m′ n′ (access am m′ p) (<-wellfounded n′))
             (λ n′ q → f m n′ am (rn n′ q))

  lex : (m n : ℕ) → P m n
  lex m n = f m n (<-wellfounded m) (<-wellfounded n)
