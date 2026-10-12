{-# OPTIONS --safe --cubical --guardedness #-}
-- P-3, cong₂: the same path built with `cong₂ _,_`, its implicit arguments left
-- to inference.
module Examples.P.P3Cong2 where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Examples.Common.Tree

size : ℕ
size = 14

module _ (x y : Fam (full size)) (p : fst x ≡ fst y) (q : snd x ≡ snd y) where
  path : x ≡ y
  path = cong₂ _,_ p q
