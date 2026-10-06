{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K14.LCohenModel {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ; module hPropView )
open import FOL.Syntax using ( Formula )
open import Forcing.BooleanAlgebra 𝒮ʟ using ( Pt; Lattice; Complement )
open import Forcing.Generic 𝒮ʟ using ( Filter )
open import Forcing.AxiomSyntax using ( PureFormula )
open import K14.LCohenGround lem
  using ( ground; κ; second; B; R; lattice; complement; complete; reading )
import K11.LWitness
import FOL.Semantics
import Forcing.Continuum
import Forcing.OrdinaryTheory
import Forcing.CohenCompletion
import Forcing.InternalBooleanSupplier
import Forcing.OrdinaryQuotient
import Forcing.CohenOrdinaryNotCH

open hPropView 𝒮ʟ

formula : Formula S 1
formula = Forcing.InternalBooleanSupplier.FromZFC.AtAlgebra.formula
  𝒮ʟ ground lem B lattice complement

Predicate : S → hProp (ℓ-suc ℓ)
Predicate = Forcing.InternalBooleanSupplier.FromZFC.AtAlgebra.Predicate
  𝒮ʟ ground lem B lattice complement

abstract
  exists : ⟨ ∃[ U ∶ S ] Predicate U ⟩
  exists = Forcing.InternalBooleanSupplier.FromZFC.AtAlgebra.exists
    𝒮ʟ ground lem B lattice complement
    (Forcing.CohenCompletion.FromZFC.OnCardinal.nontrivial 𝒮ʟ ground lem κ)

  selected : Σ[ U ∶ S ] ⟨ Predicate U ⟩
  selected = K11.LWitness.select lem formula [] exists

U : S
U = fst selected

predicate : S → hProp (ℓ-suc ℓ)
predicate p = p ∈ˢ U

abstract
  filter : Filter B R (fst (Lattice.⊥ᴮ lattice)) predicate
  filter = Forcing.InternalBooleanSupplier.FromZFC.AtAlgebra.AtRelation.decoded
    𝒮ʟ ground lem B lattice complement R reading U (snd selected)

  decides : (b : Pt B)
    → ⟨ predicate (fst b) ⊔ predicate (fst (Complement.¬ᴮ_ complement b)) ⟩
  decides b = Forcing.InternalBooleanSupplier.FromZFC.AtAlgebra.decides
    𝒮ʟ ground lem B lattice complement U (snd selected) b

structure : ZFStructureₕ (ℓ-suc ℓ)
structure = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.structure
  𝒮ʟ ground lem B lattice complement complete R reading predicate filter decides

Carrier : Type (ℓ-suc ℓ)
Carrier = ZFStructure.S structure

module Model = FOL.Semantics.At structure ⊥₀ ⊥₀-rec using ( _⊨_ )

negativeSentence : PureFormula zero
negativeSentence = Forcing.Continuum.notContinuumSentence structure

abstract
  inhabitant : Carrier
  inhabitant = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.inhabitant
    𝒮ʟ ground lem B lattice complement complete R reading predicate filter decides

  equality-reflects : (x y : Carrier) → ⟨ hPropView._≈ˢ_ structure x y ⟩ → x ≡ y
  equality-reflects = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.equality-reflects
    𝒮ʟ ground lem B lattice complement complete R reading predicate filter decides

  equality-realizes : (x y : Carrier) → x ≡ y → ⟨ hPropView._≈ˢ_ structure x y ⟩
  equality-realizes = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.equality-realizes
    𝒮ʟ ground lem B lattice complement complete R reading predicate filter decides

  modelsZFC : Forcing.OrdinaryTheory.ModelsZFC structure
  modelsZFC = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.modelsZFC
    𝒮ʟ ground lem B lattice complement complete R reading predicate filter decides

  ordinaryZFC : Forcing.OrdinaryTheory.OrdinaryZFC structure
  ordinaryZFC = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.ordinaryZFC
    𝒮ʟ ground lem B lattice complement complete R reading predicate filter decides

  models-not-continuum : ⟨ Model._⊨_ [] negativeSentence ⟩
  models-not-continuum = Forcing.CohenOrdinaryNotCH.FromZFC.OnCardinal.WithReading.AtUltrafilter.models-not-continuum
    𝒮ʟ ground lem κ reading predicate filter decides second

  not-continuum : ⟨ Forcing.Continuum.Continuum structure ⇒ ⊥ {ℓ-suc ℓ} ⟩
  not-continuum = subst ⟨_⟩
    (Forcing.Continuum.WithConstants.not-continuum-reading structure ⊥₀ ⊥₀-rec)
    models-not-continuum
