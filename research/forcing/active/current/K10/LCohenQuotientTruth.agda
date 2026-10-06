{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K10.LCohenQuotientTruth {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import FOL.ZFStructure using ( ZFStructure; module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import Forcing.OrdinaryTheory 𝒮ʟ using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮ʟ using ( Pt; CodedComplete; Lattice )
open import Forcing.Names 𝒮ʟ using ( Name )
open import Forcing.AxiomSyntax using ( PureFormula; foundationSentence )
open import K10.LCohenUltrafilter lem
  using ( B; R; lattice; complement; predicate; filter; decides; order-reading )
import K10.LCohenCompletion
import K10.LOrdinaryZFC
import K10.LCohenAxiomValues
import Forcing.OrdinaryQuotient
import Forcing.Foundation
import FOL.Semantics

open hPropView 𝒮ʟ

private
  model : OrdinaryZFC
  model = K10.LOrdinaryZFC.ordinaryZFC lem

  complete : CodedComplete B lattice
  complete = K10.LCohenCompletion.complete lem

open import K10.LCohenQuotient lem
  using ( structure; Carrier; ValidName; value; names; values; EnvVal )

module WithConstants {κ} (K : Type κ) (ν : K → ValidName) where

  boolean-value : ∀ {n} → Formula K n → Vec S n → Pt B
  boolean-value = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.WithConstants.boolean-value
    𝒮ʟ model lem B lattice complement complete R order-reading predicate filter decides K ν

  module Model = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.WithConstants.Model
    𝒮ʟ model lem B lattice complement complete R order-reading predicate filter decides K ν using ( _⊨_ )

  abstract
    boolean-model-truth : ∀ {n} (φ : Formula K n) (γ : Vec ValidName n) (η : Vec Carrier n)
      → EnvVal γ η → predicate (fst (boolean-value φ (names γ))) ≡ Model._⊨_ η φ
    boolean-model-truth {n} φ γ η h =
      Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.WithConstants.boolean-model-truth
        𝒮ʟ model lem B lattice complement complete R order-reading predicate filter decides K ν {n = n} φ γ η h

    boolean-truth : ∀ {n} (φ : Formula K n) (γ : Vec ValidName n)
      → predicate (fst (boolean-value φ (names γ))) ≡ Model._⊨_ (values γ) φ
    boolean-truth {n} φ γ =
      Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.WithConstants.boolean-truth
        𝒮ʟ model lem B lattice complement complete R order-reading predicate filter decides K ν {n = n} φ γ

    sentence-from-top : (φ : Formula K 0) → boolean-value φ [] ≡ Lattice.⊤ᴮ lattice
      → ⟨ Model._⊨_ [] φ ⟩
    sentence-from-top φ top =
      Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.WithConstants.sentence-from-top
        𝒮ʟ model lem B lattice complement complete R order-reading predicate filter decides K ν φ top

module Sentences = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.Sentences
  𝒮ʟ model lem B lattice complement complete R order-reading predicate filter decides using ( boolean-value; sentence-from-top; module Model )
module Foundation = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.Foundation
  𝒮ʟ model lem B lattice complement complete R order-reading predicate filter decides using ( HasFoundation )

abstract
  pure-value-agreement : ∀ {n} (φ : PureFormula n) (γ : Vec S n)
    → Sentences.boolean-value φ γ ≡ K10.LCohenAxiomValues.boolean-value lem φ γ
  pure-value-agreement {n} φ γ = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.pure-value-agreement
    𝒮ʟ model lem B lattice complement complete R order-reading predicate filter decides {n = n} φ γ

  foundation-from-top : Sentences.boolean-value foundationSentence [] ≡ Lattice.⊤ᴮ lattice
    → Foundation.HasFoundation
  foundation-from-top = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.foundation-from-top
    𝒮ʟ model lem B lattice complement complete R order-reading predicate filter decides
