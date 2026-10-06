{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.CohenCompletionCCC {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Lattice )
open import Forcing.ChainCondition 𝒮 using ( CountableChainCondition )
import Forcing.OrdinaryNaturals
import Forcing.CohenCCC
import Forcing.CohenCompletion
import Forcing.RegularOpenCCC

open hPropView 𝒮 using ( S )

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model
  private module Ground = Forcing.CohenCCC.FromZFC 𝒮 model lem
  private module Completions = Forcing.CohenCompletion.FromZFC 𝒮 model lem
  private module Transfer = Forcing.RegularOpenCCC.FromZFC 𝒮 model lem

  module OnCardinal (κ : S) where

    private module Completed = Completions.OnCardinal κ
    private module Conditions = Completed.Cohen

    abstract
      countable-chain-condition : ⟨ CountableChainCondition Naturals.ω
        Completed.B Completed.R (fst (Lattice.⊥ᴮ Completed.lattice)) ⟩
      countable-chain-condition = Transfer.AtOrder.countable-chain-condition
        Conditions.carrier Conditions.relation Conditions.carrier Conditions.order Naturals.ω
        (Ground.OnCardinal.countable-chain-condition κ)
