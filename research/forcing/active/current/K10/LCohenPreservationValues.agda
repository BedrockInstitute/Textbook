{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K10.LCohenPreservationValues {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import FOL.ZFStructure using ( module hPropStructure )
open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import FOL.Semantics 𝒮ʟ using ( _^_ )
open import Forcing.OrdinaryTheory 𝒮ʟ using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮ʟ using ( Lattice; CodedComplete )
open import Forcing.Names 𝒮ʟ using ( Name )
open import Forcing.OrdinaryNaturals 𝒮ʟ using ( NaturalNumbers; naturalAt )
open import Forcing.HartogsSyntax 𝒮ʟ using ( Hartogs; hartogsAt )
open import Forcing.ChainCondition 𝒮ʟ using ( CountableChainCondition )
open import K10.LCohenUltrafilter lem using ( B; R; lattice; complement; order-reading )
open import K10.LCohenCompletion lem using ( κ; κ-reading )
open import K10.LCohenAxiomValues lem using ( boolean-value )
import K10.LOrdinaryZFC
import K10.LCohenCompletion
import K10.LCohenCompletionCCC
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryHartogs
import Forcing.CheckForcing
import Forcing.PurePreservationValues

open hPropStructure 𝒮ʟ

private
  model : OrdinaryZFC
  model = K10.LOrdinaryZFC.ordinaryZFC lem

  complete : CodedComplete B lattice
  complete = K10.LCohenCompletion.complete lem

private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮ʟ model using ( ω; omega-natural )
private module HartogsNumbers = Forcing.OrdinaryHartogs.FromZFC 𝒮ʟ model lem using ( hartogs; hartogs-law )

ω : S
ω = Naturals.ω

H : S
H = HartogsNumbers.hartogs ω

check : S → S
check = Forcing.CheckForcing.FromZFC.check 𝒮ʟ model lem (fst (Lattice.⊤ᴮ lattice))

Named : ∀ {n} → S ^ n → Type (ℓ-suc ℓ)
Named {n} γ = (i : Fin n) → ⟨ Name B (lookup i γ) ⟩

abstract
  check-name : (x : S) → ⟨ Name B (check x) ⟩
  check-name x = Forcing.CheckForcing.FromZFC.check-name 𝒮ʟ model lem B
    (fst (Lattice.⊤ᴮ lattice)) x (snd (Lattice.⊤ᴮ lattice))

  omega-natural : ⟨ NaturalNumbers ω ⟩
  omega-natural = Naturals.omega-natural

  first-hartogs : ⟨ Hartogs H ω ⟩
  first-hartogs = HartogsNumbers.hartogs-law ω

  second-hartogs : ⟨ Hartogs κ H ⟩
  second-hartogs = subst (λ J → ⟨ Hartogs J H ⟩) (sym κ-reading) (HartogsNumbers.hartogs-law H)

  countable-chain-condition : ⟨ CountableChainCondition ω B R (fst (Lattice.⊥ᴮ lattice)) ⟩
  countable-chain-condition = K10.LCohenCompletionCCC.countable-chain-condition lem

  natural-top : ∀ {n} (A : Fin n) (γ : S ^ n) → Named γ → lookup A γ ≡ check ω
    → boolean-value (naturalAt A) γ ≡ Lattice.⊤ᴮ lattice
  natural-top A γ named atW = Forcing.PurePreservationValues.FromZFC.AtAlgebra.natural-top
    𝒮ʟ model lem B lattice complement complete R order-reading A γ named ω omega-natural atW

  first-hartogs-top : ∀ {n} (A D : Fin n) (γ : S ^ n) → Named γ
    → lookup A γ ≡ check H → lookup D γ ≡ check ω
    → boolean-value (hartogsAt A D) γ ≡ Lattice.⊤ᴮ lattice
  first-hartogs-top A D γ named atH atW = Forcing.PurePreservationValues.FromZFC.AtAlgebra.first-hartogs-top
    𝒮ʟ model lem B lattice complement complete R order-reading A D γ named ω H
    omega-natural first-hartogs atH atW countable-chain-condition

  second-hartogs-top : ∀ {n} (A D : Fin n) (γ : S ^ n) → Named γ
    → lookup A γ ≡ check κ → lookup D γ ≡ check H
    → boolean-value (hartogsAt A D) γ ≡ Lattice.⊤ᴮ lattice
  second-hartogs-top A D γ named atJ atH = Forcing.PurePreservationValues.FromZFC.AtAlgebra.second-hartogs-top
    𝒮ʟ model lem B lattice complement complete R order-reading A D γ named ω H κ
    omega-natural first-hartogs second-hartogs atJ atH countable-chain-condition
