{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )

module K14.LCohenModel {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; isSheafL )
open import FOL.ZFStructure using ( ZFStructure )
open import Base.DoubleNegationSheaf using ( Ω♯⁺; ⟨_⟩♯; module Connectives )
open import FOL.Syntax using ( Formula )
open import Forcing.BooleanAlgebra 𝒮ʟ using ( Pt; Lattice; Complement )
open import Forcing.Generic 𝒮ʟ using ( Filter )
open import K14.LCohenGround nr Ω♯r
  using ( ground; κ; second; B; R; lattice; complement; complete; reading )
import K11.LWitness
import Forcing.Continuum
import Forcing.OrdinaryTheory
import Forcing.CohenCompletion
import Forcing.InternalBooleanSupplier
import Forcing.CohenOrdinaryNotCH

open ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}

formula : Formula S 1
formula = Forcing.InternalBooleanSupplier.FromZFC.AtAlgebra.formula
  𝒮ʟ ground isSheafL nr B lattice complement

Predicate : S → Ω♯⁺ ℓ
Predicate = Forcing.InternalBooleanSupplier.FromZFC.AtAlgebra.Predicate
  𝒮ʟ ground isSheafL nr B lattice complement

abstract
  exists : ⟨ ∃̃[ U ∶ S ] Predicate U ⟩♯
  exists = Forcing.InternalBooleanSupplier.FromZFC.AtAlgebra.exists
    𝒮ʟ ground isSheafL nr B lattice complement
    (Forcing.CohenCompletion.FromZFC.OnCardinal.nontrivial 𝒮ʟ ground isSheafL nr κ)

  selected : Σ[ U ∶ S ] ⟨ Predicate U ⟩♯
  selected = K11.LWitness.select nr Ω♯r formula [] exists

U : S
U = fst selected

predicate : S → Ω♯⁺ ℓ
predicate p = p ∈ˢ U

abstract
  filter : Filter B R (fst (Lattice.⊥ᴮ lattice)) predicate
  filter = Forcing.InternalBooleanSupplier.FromZFC.AtAlgebra.AtRelation.decoded
    𝒮ʟ ground isSheafL nr B lattice complement R reading U (snd selected)

  decides : (b : Pt B) → ⟨ predicate (fst b) ∨̃ predicate (fst (Complement.¬ᴮ_ complement b)) ⟩♯
  decides b = Forcing.InternalBooleanSupplier.FromZFC.AtAlgebra.decides
    𝒮ʟ ground isSheafL nr B lattice complement U (snd selected) b

private module Point = Forcing.CohenOrdinaryNotCH.FromZFC.OnCardinal.WithReading.AtUltrafilter 𝒮ʟ ground isSheafL nr κ reading predicate filter decides using ( structure; Carrier; modelsZFC; ordinaryZFC; sheafQ; negativeSentence; models-not-continuum; not-continuum; module Model )
open Point public using ( structure; Carrier; modelsZFC; ordinaryZFC; sheafQ; negativeSentence; module Model )

abstract
  inhabitant : Carrier
  inhabitant = Forcing.OrdinaryTheory.OrdinaryZFC.point ordinaryZFC

  equality-reflects : (x y : Carrier) → ⟨ ZFStructure._≈ˢ_ structure x y ⟩♯ → x ≡ y
  equality-reflects = Forcing.OrdinaryTheory.OrdinaryZFC.equality-reflects ordinaryZFC

  equality-realizes : (x y : Carrier) → x ≡ y → ⟨ ZFStructure._≈ˢ_ structure x y ⟩♯
  equality-realizes = Forcing.OrdinaryTheory.OrdinaryZFC.equality-realizes ordinaryZFC

  models-not-continuum : ⟨ Model._⊨_ [] negativeSentence ⟩♯
  models-not-continuum = Point.models-not-continuum second

NotContinuum : Type (ℓ-suc ℓ)
NotContinuum = ⟨ Forcing.Continuum.Continuum structure ⇒̃ ⊥̃ ⟩♯

abstract
  not-continuum : NotContinuum
  not-continuum = Point.not-continuum second
