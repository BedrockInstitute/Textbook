{-# OPTIONS --safe --cubical --guardedness #-}
-- EXPECT: fail
-- M-10, bad: two applications of one module with a sealed definition, at two
-- variable trees joined by a path, and a shared form that needs their seals to
-- agree by `refl`. The equation holds only propositionally, so Agda 2.8.0
-- reports
--   error: [UnequalTerms]
--   s != t of type Tree
-- The failure is fast; sharing needs the path, or each site keeps its copy.
module Examples.M.M10Bad where

open import Cubical.Foundations.Prelude
open import Examples.Common.Tree

module Walk (t : Tree) where
  opaque
    seal : Tree
    seal = mirror t

module _ (s t : Tree) (e : s ≡ t) where
  module A = Walk s
  module B = Walk t

  shared : A.seal ≡ B.seal
  shared = refl
