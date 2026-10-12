{-# OPTIONS --safe --cubical --guardedness #-}
-- EXPECT: fail
-- I-5, bad: a hypothesis whose type is constant in its implicit arguments
-- (`Full x` is `Unit` whatever `x` is) is passed to a module application as
-- it is. Agda inserts metavariables for the implicits, and no constraint
-- solves them. Agda 2.8.0 reports
--   error: [UnsolvedMetaVariables]
--   Unsolved metas at the following locations: ... (the argument t)
module Examples.I.I5Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit
open import Examples.Common.Tree

Full : Tree → Type
Full x = Unit

module M (trans : {x y : Tree} → Full x → Full y) where
  r : Full leaf → Full (node leaf leaf)
  r = trans {leaf} {node leaf leaf}

module N (t : {x y : Tree} → Full x → Full y) where
  open M t
