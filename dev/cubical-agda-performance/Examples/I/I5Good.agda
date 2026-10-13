{-# OPTIONS --safe --cubical --guardedness #-}
-- I-5, good: the hypothesis is passed eta-expanded, with its implicits bound
-- and passed on, so no metavariable is created.
module Examples.I.I5Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit
open import Examples.Common.Tree

Full : Tree → Type
Full x = Unit

module M (trans : {x y : Tree} → Full x → Full y) where
  r : Full leaf → Full (node leaf leaf)
  r = trans {leaf} {node leaf leaf}

module N (t : {x y : Tree} → Full x → Full y) where
  open M (λ {x} {y} → t {x} {y})
