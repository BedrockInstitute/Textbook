{-# OPTIONS --safe --cubical --guardedness #-}
-- A-9, good: the same conversion in a definition's own type signature.
-- --profile=definitions bills it to `inSignature`, so the profile names the
-- definition that carries the cost.
module Examples.A.A9Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit
open import Examples.Common.Tree

size : ℕ
size = 18

inSignature : Path (full size ≡ full′ size) refl (full≡full′ size) → Unit
inSignature _ = tt
