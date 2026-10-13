{-# OPTIONS --safe --cubical --guardedness #-}
-- C-26, good: one direction of the representation change, written as a
-- two-clause recursion; `refl` unfolds it once per element.
module Examples.C.C26Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.FinData using (Fin; zero; suc; FinVec)
open import Cubical.Data.Vec
open import Examples.Common.Tree

size : ℕ
size = 14

toVec : {n : ℕ} → FinVec Tree n → Vec Tree n
toVec {zero}  v = []
toVec {suc n} v = v zero ∷ toVec (λ i → v (suc i))

check : toVec {8} (λ _ → full size) ≡ replicate (full size)
check = refl
