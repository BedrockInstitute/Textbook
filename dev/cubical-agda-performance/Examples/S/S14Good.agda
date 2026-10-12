{-# OPTIONS --safe --cubical --guardedness #-}
-- S-14, good: the once-paid cost is removed by changing how the fact is
-- obtained (a lemma at a variable depth), not by sealing it.
module Examples.S.S14Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

agree : full size ≡ full′ size
agree = full≡full′ size
