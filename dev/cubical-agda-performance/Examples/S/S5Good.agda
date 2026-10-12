{-# OPTIONS --safe --cubical --guardedness #-}
-- S-5, good: the function is sealed together with its computation law, which
-- the library proves once. Consumers rewrite with the law, here in an
-- induction at a variable argument, and apply the result at the concrete one.
module Examples.S.S5Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Induction.WellFounded
open import Examples.Common.Tree

step : (n : ℕ) → ((m : ℕ) → m < n → Tree) → Tree
step zero    rec = leaf
step (suc n) rec = node (rec n ≤-refl) (rec n ≤-refl)

opaque
  f : ℕ → Tree
  f = WFI.induction <-wellfounded step

  f-eq : (n : ℕ) → f n ≡ step n (λ m _ → f m)
  f-eq = WFI.induction-compute <-wellfounded step

f≡full : (n : ℕ) → f n ≡ full n
f≡full zero    = f-eq zero
f≡full (suc n) = f-eq (suc n) ∙ cong₂ node (f≡full n) (f≡full n)

size : ℕ
size = 12

check : f size ≡ full size
check = f≡full size
