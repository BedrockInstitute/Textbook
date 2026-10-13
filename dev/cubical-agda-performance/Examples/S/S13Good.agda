{-# OPTIONS --safe --cubical --guardedness #-}
-- S-13, good: seal once and reuse the one name. When two independent copies
-- must be joined, one `unfolding` clause naming both does it, and the row that
-- needs the bodies sits inside that block.
module Examples.S.S13Good where

open import Cubical.Foundations.Prelude
open import Examples.Common.Tree

opaque
  sealed : Tree
  sealed = full 3

reused : sealed ≡ sealed
reused = refl

opaque
  copy₁ : Tree
  copy₁ = full 3

opaque
  copy₂ : Tree
  copy₂ = full 3

opaque
  unfolding copy₁ copy₂

  joined : copy₁ ≡ copy₂
  joined = refl
