{-# OPTIONS --safe --cubical --guardedness #-}
-- P-1, implicits: the bad `cong` with its implicit arguments given. The
-- stated endpoints match the goal syntactically, so neither inference nor a
-- boundary check walks the type.
module Examples.P.P1Implicit where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 14

module _ (g h : Fam (full size) → Fam (full size)) (a b : Fam (full size)) (e : a ≡ b) where
  q : g (h a) ≡ g (h b)
  q = cong {A = Fam (full size)} {B = λ _ → Fam (full size)} {x = a} {y = b} (λ p → g (h p)) e
