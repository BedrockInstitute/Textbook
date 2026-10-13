{-# OPTIONS --safe --cubical --guardedness #-}
-- S-14, bad: a seal around work that happens once. The sealed equation is
-- proved by conversion at the concrete depth and used once; it costs what the
-- unsealed `refl` of A1Bad costs.
module Examples.S.S14Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

opaque
  agree : full size ≡ full′ size
  agree = refl
