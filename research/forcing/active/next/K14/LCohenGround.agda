{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )

module K14.LCohenGround {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; isSheafL )
open import FOL.ZFStructure using ( ZFStructure )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; module Connectives )
open import FOL.ZFModel 𝒮ʟ using ( _⊆ˢ_ )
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

open ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}

opaque
  ground : OrdinaryZFC
  ground = K10.LOrdinaryZFC.ordinaryZFC nr Ω♯r

ω : S
ω = Forcing.OrdinaryNaturals.FromZFC.ω 𝒮ʟ ground isSheafL

H : S
H = Forcing.OrdinaryHartogs.FromZFC.hartogs 𝒮ʟ ground isSheafL nr ω

opaque
  κ : S
  κ = Forcing.OrdinaryHartogs.FromZFC.hartogs 𝒮ʟ ground isSheafL nr H

opaque
  unfolding κ

  second : ⟨ Hartogs κ H ⟩♯
  second = Forcing.OrdinaryHartogs.FromZFC.hartogs-law 𝒮ʟ ground isSheafL nr H

B : S
B = Forcing.CohenCompletion.FromZFC.OnCardinal.B 𝒮ʟ ground isSheafL nr κ

R : S
R = Forcing.CohenCompletion.FromZFC.OnCardinal.R 𝒮ʟ ground isSheafL nr κ

lattice : Lattice B
lattice = Forcing.CohenCompletion.FromZFC.OnCardinal.lattice 𝒮ʟ ground isSheafL nr κ

complement : Complement B lattice
complement = Forcing.CohenCompletion.FromZFC.OnCardinal.complement 𝒮ʟ ground isSheafL nr κ

complete : CodedComplete B lattice
complete = Forcing.CohenCompletion.FromZFC.OnCardinal.complete 𝒮ʟ ground isSheafL nr κ

abstract
  reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))
  reading p q = Forcing.BooleanOrder.WithOperations.entry-reading 𝒮ʟ
    (OrdinaryZFC.equality-reflects ground) (OrdinaryZFC.equality-realizes ground)
    (Forcing.OrdinaryOperations.FromZFC.hasPair 𝒮ʟ ground isSheafL)
    (Forcing.OrdinaryOperations.FromZFC.hasSeparation 𝒮ʟ ground isSheafL)
    (Forcing.OrdinaryOperations.FromZFC.hasUnion 𝒮ʟ ground isSheafL)
    (Forcing.OrdinaryOperations.FromZFC.hasPower 𝒮ʟ ground isSheafL) B p q

private module Values = Forcing.CohenBooleanValues.FromZFC.OnCardinal.WithReading 𝒮ʟ ground isSheafL nr κ reading using ( noName; ε; value; not-continuum-top )
open Values public using ( noName; ε; value )

abstract
  not-continuum-top : value notContinuumSentence ε ≡ Lattice.⊤ᴮ lattice
  not-continuum-top = Values.not-continuum-top second
