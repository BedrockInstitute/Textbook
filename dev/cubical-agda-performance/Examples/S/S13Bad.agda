{-# OPTIONS --safe --cubical --guardedness #-}
-- EXPECT: fail
-- S-13, bad: two sealed copies with identical bodies. Opaque definitions are
-- generative, so the copies never convert. Agda 2.8.0 reports
--   error: [UnequalTerms]
--   copy₁ != copy₂ of type Tree
module Examples.S.S13Bad where

open import Cubical.Foundations.Prelude
open import Examples.Common.Tree

opaque
  copy₁ : Tree
  copy₁ = full 3

opaque
  copy₂ : Tree
  copy₂ = full 3

joined : copy₁ ≡ copy₂
joined = refl
