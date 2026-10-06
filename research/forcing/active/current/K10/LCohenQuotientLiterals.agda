{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K10.LCohenQuotientLiterals {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import FOL.ZFStructure using ( ZFStructure; module hPropStructure )
open import FOL.Syntax using ( Formula )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import FOL.Semantics 𝒮ʟ using ( _^_ )
open import Forcing.OrdinaryTheory 𝒮ʟ using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮ʟ using ( Pt; CodedComplete; Lattice )
open import Forcing.Names 𝒮ʟ using ( Name )
open import Forcing.AxiomSyntax using ( foundationSentence )
open import K10.LCohenUltrafilter lem
  using ( B; R; lattice; complement; predicate; filter; decides; order-reading )
import K10.LCohenCompletion
import K10.LOrdinaryZFC
import Forcing.OrdinaryQuotient
import Forcing.Foundation
import FOL.Semantics

open hPropStructure 𝒮ʟ

private
  model : OrdinaryZFC
  model = K10.LOrdinaryZFC.ordinaryZFC lem

  complete : CodedComplete B lattice
  complete = K10.LCohenCompletion.complete lem

open import K10.LCohenQuotient lem
  using ( structure; Carrier; ValidName; value; names; values; EnvVal )

import K10.LCohenQuotientTruth

private module Named = K10.LCohenQuotientTruth.WithConstants lem ValidName id
private module Literals = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.Literals 𝒮ʟ model lem B lattice complement complete R order-reading predicate filter decides

abstract
  literal-truth : ∀ {n} (φ : Formula Carrier n) (η : Vec Carrier n)
    → ∥ Σ[ ψ ∈ Formula ValidName n ] Σ[ γ ∈ Vec ValidName n ]
      (mapFo value ψ ≡ φ) × EnvVal γ η
      × (predicate (fst (Named.boolean-value ψ (names γ))) ≡ Literals._⊨_ η φ) ∥₁
  literal-truth = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.literal-truth
    𝒮ʟ model lem B lattice complement complete R order-reading predicate filter decides
