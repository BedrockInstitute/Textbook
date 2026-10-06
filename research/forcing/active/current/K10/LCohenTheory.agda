{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K10.LCohenTheory {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import Forcing.BooleanAlgebra 𝒮ʟ using ( CodedComplete )
open import K10.LCohenUltrafilter lem
  using ( B; R; lattice; complement; predicate; filter; decides; order-reading )
open import K10.LCohenQuotient lem using ( structure )
import Forcing.OrdinaryTheory
import Forcing.OrdinaryQuotient
import K10.LOrdinaryZFC
import K10.LCohenCompletion

private
  model : Forcing.OrdinaryTheory.OrdinaryZFC 𝒮ʟ
  model = K10.LOrdinaryZFC.ordinaryZFC lem

  complete : CodedComplete B lattice
  complete = K10.LCohenCompletion.complete lem

abstract
  modelsZFC : Forcing.OrdinaryTheory.ModelsZFC structure
  modelsZFC = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.modelsZFC
    𝒮ʟ model lem B lattice complement complete R order-reading predicate filter decides

  ordinaryZFC : Forcing.OrdinaryTheory.OrdinaryZFC structure
  ordinaryZFC = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra.AtUltrafilter.ordinaryZFC
    𝒮ʟ model lem B lattice complement complete R order-reading predicate filter decides
