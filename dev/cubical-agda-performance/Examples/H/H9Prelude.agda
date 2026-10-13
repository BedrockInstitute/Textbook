{-# OPTIONS --safe --cubical --guardedness #-}
-- H-9, first rung of an import ladder: the cubical prelude and nothing else.
-- The module has no content of its own, so its time and peak memory are what
-- loading this import list costs. Compare the next rungs, `H9Tree` and
-- `H9Hierarchy`, and the runner's floor line, which imports everything.
module Examples.H.H9Prelude where

open import Cubical.Foundations.Prelude
