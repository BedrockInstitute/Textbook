{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K10.LCohenCompletionCCC {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import Forcing.OrdinaryTheory 𝒮ʟ using ( OrdinaryZFC )
open import Forcing.ChainCondition 𝒮ʟ using ( CountableChainCondition )
open import Forcing.BooleanAlgebra 𝒮ʟ using ( Lattice )
open import K10.LCohenCompletion lem using ( κ; B; R; lattice )
import K10.LOrdinaryZFC
import Forcing.OrdinaryNaturals
import Forcing.CohenCompletionCCC

private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮ʟ (K10.LOrdinaryZFC.ordinaryZFC lem) using ( ω )

ChainCondition : Type (ℓ-suc ℓ)
ChainCondition = ⟨ CountableChainCondition Naturals.ω B R (fst (Lattice.⊥ᴮ lattice)) ⟩

abstract
  countable-chain-condition : ChainCondition
  countable-chain-condition = Forcing.CohenCompletionCCC.FromZFC.OnCardinal.countable-chain-condition
    𝒮ʟ (K10.LOrdinaryZFC.ordinaryZFC lem) lem κ
