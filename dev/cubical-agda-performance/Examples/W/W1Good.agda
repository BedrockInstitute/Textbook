{-# OPTIONS --safe --cubical --guardedness #-}
-- W-1, good: an outer recursion on the first accessibility proof and an inner
-- recursion on the second, with no alias.
module Examples.W.W1Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Induction.WellFounded

module _ (P : ℕ → ℕ → Type)
         (step : (m n : ℕ) → ((m′ : ℕ) → m′ < m → (n′ : ℕ) → P m′ n′)
                           → ((n′ : ℕ) → n′ < n → P m n′) → P m n) where
  outer : (m : ℕ) → Acc _<_ m → (n : ℕ) → P m n
  outer m (acc rm) n = inner n (<-wellfounded n)
    where
      inner : (n : ℕ) → Acc _<_ n → P m n
      inner n (acc rn) =
        step m n (λ m′ p n′ → outer m′ (rm m′ p) n′) (λ n′ q → inner n′ (rn n′ q))

  lex : (m n : ℕ) → P m n
  lex m = outer m (<-wellfounded m)
