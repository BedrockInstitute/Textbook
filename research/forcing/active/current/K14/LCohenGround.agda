{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K14.LCohenGround {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import FOL.ZFStructure using ( module hPropStructure )
open import FOL.ZFModel 𝒮ʟ using ( _⊆ˢ_ )
open import FOL.Semantics 𝒮ʟ using ( _^_ )
open import Forcing.OrdinaryTheory 𝒮ʟ using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮ʟ using ( Pt; Lattice; Complement; CodedComplete )
open import Forcing.Coding 𝒮ʟ using ( Entry )
open import Forcing.HartogsSyntax 𝒮ʟ using ( Hartogs )
open import Forcing.Continuum 𝒮ʟ using ( notContinuumSentence )
open import Forcing.AxiomSyntax using ( PureFormula )
import K10.LOrdinaryZFC
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryHartogs
import Forcing.OrdinaryOperations
import Forcing.CohenCompletion
import Forcing.CohenBooleanValues
import Forcing.BooleanOrder
import Forcing.BooleanAxiomValues

open hPropStructure 𝒮ʟ

opaque
  ground : OrdinaryZFC
  ground = K10.LOrdinaryZFC.ordinaryZFC lem

ω : S
ω = Forcing.OrdinaryNaturals.FromZFC.ω 𝒮ʟ ground

H : S
H = Forcing.OrdinaryHartogs.FromZFC.hartogs 𝒮ʟ ground lem ω

opaque
  κ : S
  κ = Forcing.OrdinaryHartogs.FromZFC.hartogs 𝒮ʟ ground lem H

opaque
  unfolding κ

  second : ⟨ Hartogs κ H ⟩
  second = Forcing.OrdinaryHartogs.FromZFC.hartogs-law 𝒮ʟ ground lem H

B : S
B = Forcing.CohenCompletion.FromZFC.OnCardinal.B 𝒮ʟ ground lem κ

R : S
R = Forcing.CohenCompletion.FromZFC.OnCardinal.R 𝒮ʟ ground lem κ

lattice : Lattice B
lattice = Forcing.CohenCompletion.FromZFC.OnCardinal.lattice 𝒮ʟ ground lem κ

complement : Complement B lattice
complement = Forcing.CohenCompletion.FromZFC.OnCardinal.complement 𝒮ʟ ground lem κ

complete : CodedComplete B lattice
complete = Forcing.CohenCompletion.FromZFC.OnCardinal.complete 𝒮ʟ ground lem κ

abstract
  reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))
  reading p q = Forcing.BooleanOrder.WithOperations.entry-reading 𝒮ʟ
    (OrdinaryZFC.equality-reflects ground) (OrdinaryZFC.equality-realizes ground)
    (Forcing.OrdinaryOperations.FromZFC.hasPair 𝒮ʟ ground)
    (Forcing.OrdinaryOperations.FromZFC.hasSeparation 𝒮ʟ ground)
    (Forcing.OrdinaryOperations.FromZFC.hasUnion 𝒮ʟ ground)
    (Forcing.OrdinaryOperations.FromZFC.hasPower 𝒮ʟ ground) B p q

value : ∀ {n} → PureFormula n → S ^ n → Pt B
value = Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.value
  𝒮ʟ ground lem B lattice complement complete R reading

abstract
  not-continuum-top : value notContinuumSentence [] ≡ Lattice.⊤ᴮ lattice
  not-continuum-top = Forcing.CohenBooleanValues.FromZFC.OnCardinal.WithReading.not-continuum-top
    𝒮ʟ ground lem κ reading second
