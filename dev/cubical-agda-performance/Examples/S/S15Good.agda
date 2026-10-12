{-# OPTIONS --safe --cubical --guardedness #-}
-- S-15, good: the matching cure for a spelling mismatch is to remove the
-- conversion (transport along the lemma proved at a variable), not to seal.
module Examples.S.S15Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

module _ (P : Tree → Type) (R : Type) where
  lemma : P (full′ size) → R → R
  lemma _ r = r

  use : P (full size) → R → R
  use x = lemma (subst P (full≡full′ size) x)
