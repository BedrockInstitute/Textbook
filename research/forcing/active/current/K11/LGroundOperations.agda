{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K11.LGroundOperations {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import FOL.ZFStructure using ( module hPropStructure )
import K11.LCountableTransitive
import K11.LGroundTheory
import Forcing.EntryInduction
import Forcing.WellOrder

module Ground = K11.LCountableTransitive {ℓ} lem

open hPropStructure Ground.structure
private module Induction = Forcing.EntryInduction Ground.structure using ( MembershipInduction )
private module WellOrders = Forcing.WellOrder Ground.structure

private module Ordinary = K11.LGroundTheory {ℓ} lem
open Ordinary public using ( reflect; realize )
open Ordinary.Operations public
  using ( extensional; hasEmpty; hasPair; hasUnion; hasSeparation; hasPower; hasCollection; hasReplacement; hasInfinity )

membership-induction : Induction.MembershipInduction
membership-induction = Ordinary.Induction.membership-induction

hasWellOrder : WellOrders.HasWellOrder
hasWellOrder = Ordinary.WellOrders.hasWellOrder
