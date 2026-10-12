{-# OPTIONS --safe --cubical --guardedness #-}
-- EXPECT: fail
-- A-3, blocked: the unifier inverts `map suc` against a concrete list one
-- element at a time. Agda 2.8.0 inverts 49 elements and then leaves the
-- constraint blocked instead of failing early or finishing:
--   error: [UnsolvedConstraints]
--   map suc _xs_378 = 151 ∷ upto 150 : List ℕ (blocked on _xs_378)
-- With `run.sh --size 40` the inversion completes and the module checks.
-- Compare A3Bad, where a shorter inversion completes but normalizes the whole
-- argument.
module Examples.A.A3Blocked where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.List

data Q : List ℕ → Type where
  q : (xs : List ℕ) → Q xs

data R : List ℕ → Type where
  r : (xs : List ℕ) → R xs

lemma : {xs : List ℕ} → Q (map suc xs) → R xs
lemma {xs} _ = r xs

upto : ℕ → List ℕ
upto zero    = []
upto (suc n) = suc n ∷ upto n

size : ℕ
size = 200

x : Q (upto size)
x = q _

use : Σ (List ℕ) R
use = _ , lemma x
