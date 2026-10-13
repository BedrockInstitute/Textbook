{-# OPTIONS --safe --cubical --guardedness #-}
-- W-3, good: strong induction on the outer index, with the inner accessibility
-- recursion in a module that carries the outer hypothesis. No measure, no
-- arithmetic obligation; the result is sealed with its computation law (S-5).
module Examples.W.W3Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Induction.WellFounded

module _ (Q : ℕ → ℕ → Type)
         (step : (m n : ℕ) → ((m′ : ℕ) → m′ < m → (n′ : ℕ) → Q m′ n′)
                           → ((n′ : ℕ) → n′ < n → Q m n′) → Q m n) where
  module Inner (m : ℕ) (ih : (m′ : ℕ) → m′ < m → (n : ℕ) → Q m′ n) where
    inner : (n : ℕ) → Acc _<_ n → Q m n
    inner n (acc rn) = step m n ih (λ n′ q → inner n′ (rn n′ q))

  outer-step : (m : ℕ) → ((m′ : ℕ) → m′ < m → (n : ℕ) → Q m′ n) → (n : ℕ) → Q m n
  outer-step m ih n = Inner.inner m ih n (<-wellfounded n)

  opaque
    lex : (m n : ℕ) → Q m n
    lex = WFI.induction <-wellfounded {P = λ m → (n : ℕ) → Q m n} outer-step

    lex-eq : (m : ℕ) → lex m ≡ outer-step m (λ m′ _ → lex m′)
    lex-eq = WFI.induction-compute <-wellfounded {P = λ m → (n : ℕ) → Q m n} outer-step
