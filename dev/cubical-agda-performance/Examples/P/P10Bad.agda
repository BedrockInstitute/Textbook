{-# OPTIONS --safe --cubical --guardedness #-}
-- P-10, bad: a reading transports `x` out along `full≡full′ size` and back
-- along its `sym`, and a consumer uses the result where `x` is expected. The
-- round trip buys nothing, and the comparison with `x` computes both
-- transports through every level of the family.
module Examples.P.P10Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

module _ (Q : Fam (full size) → Type) (x : Fam (full size)) (q : Q x) where
  back : Fam (full size)
  back = subst {x = full′ size} {y = full size} Fam (sym (full≡full′ size))
           (subst {x = full size} {y = full′ size} Fam (full≡full′ size) x)

  use : Q back
  use = q
