{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )

module K14.LCohenGround {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import L.Constructible {ℓ} Ω♯r using ( 𝒮̄ʟ )
open import K10.LDescribes {ℓ} Ω♯r using ( definableL )
open import FOL.ZFStructure using ( ZFStructure; stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.ZFModel 𝒮̄ʟ stableTruth using ( _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮̄ʟ using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮̄ʟ using ( Pt; Lattice; Complement; CodedComplete )
open import Forcing.Coding 𝒮̄ʟ using ( Entry )
open import Forcing.HartogsSyntax 𝒮̄ʟ using ( Hartogs )
open import Forcing.Continuum 𝒮̄ʟ using ( notContinuumSentence )
open import Forcing.AxiomSyntax using ( PureFormula )
import K10.LOrdinaryZFC
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryHartogs
import Forcing.OrdinaryOperations
import Forcing.CohenCompletion
import Forcing.CohenBooleanValues
import Forcing.BooleanOrder
open import Forcing.Stable using ( _∧̃_ )

open ZFStructure 𝒮̄ʟ using ( S; _∈ˢ_ )

opaque
  ground : OrdinaryZFC
  ground = K10.LOrdinaryZFC.ordinaryZFC ds Ω♯r

ω : S
ω = Forcing.OrdinaryNaturals.FromZFC.ω 𝒮̄ʟ ground (definableL ds)

H : S
H = Forcing.OrdinaryHartogs.FromZFC.hartogs 𝒮̄ʟ ground (definableL ds) ω

opaque
  κ : S
  κ = Forcing.OrdinaryHartogs.FromZFC.hartogs 𝒮̄ʟ ground (definableL ds) H

opaque
  unfolding κ

  second : ⟨ Hartogs κ H ⟩♯
  second = Forcing.OrdinaryHartogs.FromZFC.hartogs-law 𝒮̄ʟ ground (definableL ds) H

B : S
B = Forcing.CohenCompletion.FromZFC.OnCardinal.B 𝒮̄ʟ ground (definableL ds) κ

R : S
R = Forcing.CohenCompletion.FromZFC.OnCardinal.R 𝒮̄ʟ ground (definableL ds) κ

lattice : Lattice B
lattice = Forcing.CohenCompletion.FromZFC.OnCardinal.lattice 𝒮̄ʟ ground (definableL ds) κ

complement : Complement B lattice
complement = Forcing.CohenCompletion.FromZFC.OnCardinal.complement 𝒮̄ʟ ground (definableL ds) κ

complete : CodedComplete B lattice
complete = Forcing.CohenCompletion.FromZFC.OnCardinal.complete 𝒮̄ʟ ground (definableL ds) κ

abstract
  reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))
  reading p q = Forcing.BooleanOrder.WithOperations.entry-reading 𝒮̄ʟ
    (OrdinaryZFC.equality-reflects ground) (OrdinaryZFC.equality-realizes ground)
    (Forcing.OrdinaryOperations.FromZFC.hasPair 𝒮̄ʟ ground (definableL ds))
    (Forcing.OrdinaryOperations.FromZFC.hasSeparation 𝒮̄ʟ ground (definableL ds))
    (Forcing.OrdinaryOperations.FromZFC.hasUnion 𝒮̄ʟ ground (definableL ds))
    (Forcing.OrdinaryOperations.FromZFC.hasPower 𝒮̄ʟ ground (definableL ds)) B p q

private module Values = Forcing.CohenBooleanValues.FromZFC.OnCardinal.WithReading 𝒮̄ʟ ground (definableL ds) κ reading using ( noName; ε; value; not-continuum-top )
open Values public using ( noName; ε; value )

abstract
  not-continuum-top : value notContinuumSentence ε ≡ Lattice.⊤ᴮ lattice
  not-continuum-top = Values.not-continuum-top second
