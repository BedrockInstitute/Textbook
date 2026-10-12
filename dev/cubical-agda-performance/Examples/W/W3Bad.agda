{-# OPTIONS --safe --cubical --guardedness #-}
-- W-3, bad: the same lexicographic recursion with an explicit measure that
-- Agda does not need: a fuel argument bounding the outer index, so every
-- outer call carries an arithmetic obligation, and the base case refutes one.
module Examples.W.W3Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Empty as ⊥
open import Cubical.Induction.WellFounded

module _ (Q : ℕ → ℕ → Type)
         (step : (m n : ℕ) → ((m′ : ℕ) → m′ < m → (n′ : ℕ) → Q m′ n′)
                           → ((n′ : ℕ) → n′ < n → Q m n′) → Q m n) where
  f     : (k m : ℕ) → m ≤ k → (n : ℕ) → Acc _<_ n → Q m n
  outer : (k m : ℕ) → m ≤ k → (m′ : ℕ) → m′ < m → (n′ : ℕ) → Q m′ n′

  f k m mk n (acc rn) = step m n (outer k m mk) (λ n′ q → f k m mk n′ (rn n′ q))

  outer zero    m mk m′ p n′ = ⊥.rec (¬-<-zero (<≤-trans p mk))
  outer (suc k) m mk m′ p n′ =
    f k m′ (pred-≤-pred (≤-trans p mk)) n′ (<-wellfounded n′)

  lex : (m n : ℕ) → Q m n
  lex m n = f m m ≤-refl n (<-wellfounded n)
