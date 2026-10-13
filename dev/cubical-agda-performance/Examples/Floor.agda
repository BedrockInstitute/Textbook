{-# OPTIONS --safe --cubical --guardedness #-}
-- The floor: every module that the examples import, and nothing else. The
-- runner checks this module cold before the targets, so its time is the cost
-- of loading the imports in that session (Q-10).
module Examples.Floor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Univalence
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.List
open import Cubical.Data.Empty
open import Cubical.Data.Unit
open import Cubical.Data.Bool
open import Cubical.Data.Sum
open import Cubical.HITs.PropositionalTruncation
open import Cubical.Induction.WellFounded
open import Agda.Builtin.List
open import Agda.Builtin.Unit
import Agda.Builtin.Reflection
open import Cubical.Reflection.Base
open import Cubical.Relation.Nullary
open import Examples.Common.Tree
open import Examples.Common.Kit
open import Examples.Common.Formula
open import Examples.Common.Hierarchy
