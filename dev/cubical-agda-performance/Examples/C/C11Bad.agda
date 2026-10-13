{-# OPTIONS --safe --cubical --guardedness #-}
-- C-11, bad: a consumer states its fact at the first component of a witness
-- computed by induction. The statement is compared with `P (full′ size)`, so
-- the checker runs the induction to the leaves and compares the result.
module Examples.C.C11Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Examples.Common.Tree

witness : (n : ℕ) → Σ Tree (λ t → t ≡ full n)
witness zero    = leaf , refl
witness (suc n) = node (fst (witness n)) (fst (witness n))
                , cong₂ node (snd (witness n)) (snd (witness n))

size : ℕ
size = 17

module _ (P : Tree → Type) where
  use : P (fst (witness size)) → P (full′ size)
  use h = h
