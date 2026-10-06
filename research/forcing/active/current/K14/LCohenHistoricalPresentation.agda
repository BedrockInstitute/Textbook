{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K14.LCohenHistoricalPresentation {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import L.Axioms.Basic {ℓ} using ( regularityL )
open import FOL.ZFStructure using ( module hPropView )
open import Forcing.Names 𝒮ʟ using ( Name )
import K14.LCohenGround
import Compatibility.ChainConditions
import Forcing.Cohen
import Forcing.FiniteMapChainConditions
import Forcing.NamePredicateAlignment

open hPropView 𝒮ʟ
private module Ground = K14.LCohenGround lem using ( B; ground; κ; ω )
private module Conditions = Forcing.Cohen.FromZFC.OnCardinal 𝒮ʟ Ground.ground lem Ground.κ using ( carrier )
private module Historical = Forcing.FiniteMapChainConditions.FromZFC.OnCohen 𝒮ʟ Ground.ground lem Ground.κ using ( carrier; carrier-agreement; ccc₁; ccc₂; ccc₃; order )
private module Old = Compatibility.ChainConditions 𝒮ʟ using ( CCC₁ᴵ; CCC₂ᴵ; CCC₃ᴵ )

carrier order : S
carrier = Historical.carrier
order = Historical.order

abstract
  carrier-agreement : carrier ≡ Conditions.carrier
  carrier-agreement = Historical.carrier-agreement

  ccc₁ : ⟨ Old.CCC₁ᴵ carrier order Ground.ω ⟩
  ccc₁ = Historical.ccc₁

  ccc₂ : ⟨ Old.CCC₂ᴵ carrier order Ground.ω ⟩
  ccc₂ = Historical.ccc₂

  ccc₃ : ⟨ Old.CCC₃ᴵ carrier order Ground.ω ⟩
  ccc₃ = Historical.ccc₃

module Names = Forcing.NamePredicateAlignment.FromZFC 𝒮ʟ Ground.ground regularityL using ( module OnCanonicalWeights )
module PosetNames = Names.OnCanonicalWeights Conditions.carrier using ( name-agreement; module Old )
module BooleanNames = Names.OnCanonicalWeights Ground.B using ( name-agreement; module Old )

abstract
  poset-name-agreement : (t : S) → PosetNames.Old.IsName t ≡ Name Conditions.carrier t
  poset-name-agreement = PosetNames.name-agreement

  boolean-name-agreement : (t : S) → BooleanNames.Old.IsName t ≡ Name Ground.B t
  boolean-name-agreement = BooleanNames.name-agreement
