{-# OPTIONS --safe --cubical --guardedness #-}
-- S-10, bad: a case split on a decision that is stuck (here a decision
-- supplied as a module parameter, as an excluded-middle assumption would be)
-- is kept only to stop `barrier` from unfolding. Both branches are the same,
-- and every fact about `barrier` needs the same split.
module Examples.S.S10Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit
open import Cubical.Relation.Nullary
open import Examples.Common.Tree

size : ℕ
size = 18

pick : Dec Unit → Tree
pick (yes _) = full size
pick (no _)  = full size

pick-spec : (d : Dec Unit) → pick d ≡ full′ size
pick-spec (yes _) = full≡full′ size
pick-spec (no _)  = full≡full′ size

module _ (decide : Dec Unit) where
  barrier : Tree
  barrier = pick decide

  barrier-spec : barrier ≡ full′ size
  barrier-spec = pick-spec decide
