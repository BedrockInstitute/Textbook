{-# OPTIONS --safe --cubical --guardedness #-}
-- S-15, bad (case 11): the sealed name is the invoked lemma, not the operation
-- whose argument is converted. The argument's type is still compared with the
-- lemma's domain, and that conversion unfolds both trees.
module Examples.S.S15Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

module _ (P : Tree → Type) (R : Type) where
  opaque
    lemma : P (full′ size) → R → R
    lemma _ r = r

  use : P (full size) → R → R
  use x = lemma x
