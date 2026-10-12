{-# OPTIONS --safe --cubical --guardedness #-}
-- W-1, alias: one recursion on two accessibility proofs, lexicographically. The
-- inner call passes the outer proof on, unchanged, through an at-pattern
-- alias. Agda 2.8.0 accepts it.
module Examples.W.W1Alias where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Induction.WellFounded

module _ (P : ℕ → ℕ → Type)
         (step : (m n : ℕ) → ((m′ : ℕ) → m′ < m → (n′ : ℕ) → P m′ n′)
                           → ((n′ : ℕ) → n′ < n → P m n′) → P m n) where
  f : (m n : ℕ) → Acc _<_ m → Acc _<_ n → P m n
  f m n am@(acc rm) (acc rn) =
    step m n (λ m′ p n′ → f m′ n′ (rm m′ p) (<-wellfounded n′))
             (λ n′ q → f m n′ am (rn n′ q))

  lex : (m n : ℕ) → P m n
  lex m n = f m n (<-wellfounded m) (<-wellfounded n)
