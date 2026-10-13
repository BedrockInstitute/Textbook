{-# OPTIONS --safe --cubical --guardedness #-}
-- S-12, good: every binding in the opaque block, including `where` locals,
-- has a written type, and the block starts at column 0.
module Examples.S.S12Good where

open import Cubical.Foundations.Prelude
open import Examples.Common.Tree

opaque
  big : Tree
  big = node l l
    where
    l : Tree
    l = full 3
