{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )

module K14.LCohenModel {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import L.Constructible {ℓ} Ω♯r using ( 𝒮̄ʟ )
open import K10.LDescribes {ℓ} Ω♯r using ( definableL )
open import FOL.ZFStructure using ( ZFStructure )
open import Base.DoubleNegationSheaf using ( Ω♯; ⟨_⟩♯ )
open import FOL.Syntax using ( Formula )
open import Forcing.BooleanAlgebra 𝒮̄ʟ using ( Pt; Lattice; Complement )
open import Forcing.Generic 𝒮̄ʟ using ( Filter )
open import K14.LCohenGround ds Ω♯r
  using ( ground; κ; second; B; R; lattice; complement; complete; reading )
import K11.LWitness
import Forcing.Continuum
import Forcing.OrdinaryTheory
import Forcing.CohenCompletion
import Forcing.InternalBooleanSupplier
import Forcing.CohenOrdinaryNotCH
open import Forcing.Stable using ( ⊥̃; _⇒̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax )

open ZFStructure 𝒮̄ʟ using ( S; _∈ˢ_ )

formula : Formula S 1
formula = Forcing.InternalBooleanSupplier.FromZFC.AtAlgebra.formula
  𝒮̄ʟ ground (definableL ds) B lattice complement

Predicate : S → Ω♯ (ℓ-suc ℓ)
Predicate = Forcing.InternalBooleanSupplier.FromZFC.AtAlgebra.Predicate
  𝒮̄ʟ ground (definableL ds) B lattice complement

abstract
  exists : ⟨ ∃̄[ U ∶ S ] Predicate U ⟩♯
  exists = Forcing.InternalBooleanSupplier.FromZFC.AtAlgebra.exists
    𝒮̄ʟ ground (definableL ds) B lattice complement
    (Forcing.CohenCompletion.FromZFC.OnCardinal.nontrivial 𝒮̄ʟ ground (definableL ds) κ)

  selected : Σ[ U ∶ S ] ⟨ Predicate U ⟩♯
  selected = K11.LWitness.select ds Ω♯r formula [] exists

U : S
U = fst selected

predicate : S → Ω♯ (ℓ-suc ℓ)
predicate p = p ∈ˢ U

abstract
  filter : Filter B R (fst (Lattice.⊥ᴮ lattice)) predicate
  filter = Forcing.InternalBooleanSupplier.FromZFC.AtAlgebra.AtRelation.decoded
    𝒮̄ʟ ground (definableL ds) B lattice complement R reading U (snd selected)

  decides : (b : Pt B) → ⟨ predicate (fst b) ∨̄ predicate (fst (Complement.¬ᴮ_ complement b)) ⟩♯
  decides b = Forcing.InternalBooleanSupplier.FromZFC.AtAlgebra.decides
    𝒮̄ʟ ground (definableL ds) B lattice complement U (snd selected) b

private module Point = Forcing.CohenOrdinaryNotCH.FromZFC.OnCardinal.WithReading.AtUltrafilter 𝒮̄ʟ ground (definableL ds) κ reading predicate filter decides using ( structure; Carrier; modelsZFC; ordinaryZFC; describesQ; negativeSentence; models-not-continuum; not-continuum; module Model )
open Point public using ( structure; Carrier; modelsZFC; ordinaryZFC; describesQ; negativeSentence; module Model )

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
