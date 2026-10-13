{-# OPTIONS --safe --cubical --guardedness #-}
-- C-17, bad: the certificate is computed on the placed tree. `place` shifts
-- every atom into the next slot, and the certificate `check (place φ) ≡ true`
-- is checked by `refl`, which builds the placed tree and walks it.
module Examples.C.C17Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Bool
open import Examples.Common.Formula

place : Form → Form
place (atom k) = atom (suc k)
place (φ ∧f ψ) = place φ ∧f place ψ

check : Form → Bool
check (atom k) = true
check (φ ∧f ψ) = check φ and check ψ

size : ℕ
size = 18

certified : check (place (conj size)) ≡ true
certified = refl
