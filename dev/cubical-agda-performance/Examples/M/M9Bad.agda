{-# OPTIONS --safe --cubical --guardedness #-}
-- M-9, bad: a special case obtained by instantiating the whole generic module
-- (Kit, 24 lemmas) at the concrete point inside the proof body. The
-- application is elaborated eagerly and copies every lemma at the concrete
-- arguments to read one of them.
module Examples.M.M9Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree
open import Examples.Common.Kit

size : ℕ
size = 16

special : full size ≡ full size
special = X.d₃
  where module X = Kit (full≡full′ size) (sym (full≡full′ size))
