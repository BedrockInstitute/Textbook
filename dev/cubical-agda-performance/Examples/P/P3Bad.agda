{-# OPTIONS --safe --cubical --guardedness #-}
-- P-3, bad: a path between pairs built with `ΣPathP`, its implicit arguments
-- left to inference, at a pair type whose components are `Fam` at a concrete
-- tree (the bad form of I-3).
module Examples.P.P3Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Examples.Common.Tree

size : ℕ
size = 14

module _ (x y : Fam (full size)) (p : fst x ≡ fst y) (q : snd x ≡ snd y) where
  path : x ≡ y
  path = ΣPathP (p , q)
