{-# OPTIONS --safe --cubical --guardedness #-}
-- EXPECT: fail
-- Q-26: to read the exact type that Agda expects at a slot, put a cheap value
-- of a wrong type there. Here the slot is the last argument of `subst`, whose
-- type Agda computes from the path, and the value is the tree `full 0`. Agda
-- 2.8.0 rejects it and prints the expected type, with the implicit endpoints
-- of `subst` already solved:
--
--   Tree !=< P (full 2)
--   when checking that the inferred type of an application
--     Tree
--   matches the expected type
--     P (full 2)
module Examples.Q.Q26Probe where

open import Cubical.Foundations.Prelude
open import Examples.Common.Tree

module _ (P : Tree → Type) where
  probe : P (full′ 2)
  probe = subst P (full≡full′ 2) (full 0)
