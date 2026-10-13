{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )

module K11.LGroundOperations {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where

import K11.LCountableTransitive
import K11.LGroundTheory
import Forcing.EntryInduction
import Forcing.WellOrder

module Ground = K11.LCountableTransitive {ℓ} ds Ω♯r using ( structure )

private module Induction = Forcing.EntryInduction Ground.structure using ( MembershipInduction )
private module WellOrders = Forcing.WellOrder Ground.structure using ( HasWellOrder )

private module Ordinary = K11.LGroundTheory {ℓ} ds Ω♯r using ( realize; reflect; module Induction; module Operations; module WellOrders )
open Ordinary public using ( reflect; realize )
open Ordinary.Operations public
  using ( extensional; hasEmpty; hasPair; hasUnion; hasSeparation; hasPower; hasCollection; hasReplacement; hasInfinity )

membership-induction : Induction.MembershipInduction
membership-induction = Ordinary.Induction.membership-induction

hasWellOrder : WellOrders.HasWellOrder
hasWellOrder = Ordinary.WellOrders.hasWellOrder
