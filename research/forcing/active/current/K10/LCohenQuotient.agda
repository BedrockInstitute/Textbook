{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K10.LCohenQuotient {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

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

structure : ZFStructure (ℓ-suc ℓ)
structure = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.structure
  𝒮ʟ model lem B lattice complement complete R order-reading predicate filter decides

Carrier : Type (ℓ-suc ℓ)
Carrier = ZFStructure.S structure

ValidName : Type (ℓ-suc ℓ)
ValidName = Σ[ t ∈ S ] ⟨ Name B t ⟩

value : ValidName → Carrier
value = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.value
  𝒮ʟ model lem B lattice complement complete R order-reading predicate filter decides

names : ∀ {n} → Vec ValidName n → S ^ n
names = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.names
  𝒮ʟ model lem B lattice complement complete R order-reading predicate filter decides

values : ∀ {n} → Vec ValidName n → Vec Carrier n
values = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.values
  𝒮ʟ model lem B lattice complement complete R order-reading predicate filter decides

EnvVal : ∀ {n} → Vec ValidName n → Vec Carrier n → Type (ℓ-suc ℓ)
EnvVal γ η = ∀ i → value (lookup i γ) ≡ lookup i η

abstract
  equality-reflects : (x y : Carrier) → ⟨ hPropStructure._≈ˢ_ structure x y ⟩ → x ≡ y
  equality-reflects = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.equality-reflects
    𝒮ʟ model lem B lattice complement complete R order-reading predicate filter decides

  equality-realizes : (x y : Carrier) → x ≡ y → ⟨ hPropStructure._≈ˢ_ structure x y ⟩
  equality-realizes = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.equality-realizes
    𝒮ʟ model lem B lattice complement complete R order-reading predicate filter decides

  inhabitant : Carrier
  inhabitant = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.inhabitant
    𝒮ʟ model lem B lattice complement complete R order-reading predicate filter decides
