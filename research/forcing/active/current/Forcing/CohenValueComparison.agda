{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CohenValueComparison {ℓ} (𝒮 : ZFStructure ℓ) where

open import FOL.ZFStructure using ( module hPropStructure )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( _^_ )
open import Forcing.Generic 𝒮 using ( Generic; Truth )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; _≤ᴮ_ )
import Forcing.Cohen
import Forcing.CohenCompletion
import Forcing.RegularOpenNames
import Forcing.RegularOpenGenericCorrespondence
import Forcing.FormulaCode
import Forcing.RegularOpenFormulas
import Forcing.RegularOpenValues

open hPropStructure 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  module OnCardinal (κ : S) where

    module Cohen = Forcing.Cohen.FromZFC.OnCardinal 𝒮 model lem κ using ( carrier; relation; order; positive )
    private module Names = Forcing.RegularOpenNames.FromZFC.AtOrder 𝒮 model lem Cohen.carrier Cohen.relation Cohen.carrier Cohen.order using ( to-boolean; to-boolean-valid )

    B : S
    B = Forcing.CohenCompletion.FromZFC.OnCardinal.B 𝒮 model lem κ

    principal : S → Pt B
    principal = Forcing.CohenCompletion.FromZFC.OnCardinal.Completion.principal 𝒮 model lem κ

    image : ∀ {n} → S ^ n → S ^ n
    image = Forcing.RegularOpenFormulas.FromZFC.AtOrder.image
      𝒮 model lem Cohen.carrier Cohen.relation Cohen.carrier Cohen.order

    Named : ∀ {n} → S ^ n → Type ℓ
    Named γ = ∀ i → ⟨ Name Cohen.carrier (lookup i γ) ⟩

    forward : (S → hProp ℓ) → S → hProp ℓ
    forward = Forcing.RegularOpenGenericCorrespondence.FromZFC.AtOrder.forward
      𝒮 model lem Cohen.carrier Cohen.relation Cohen.carrier Cohen.order

    module WithConstants {ν} (K : Type ν) (ι : K → S)
      (constants : (c : K) → ⟨ Name Cohen.carrier (ι c) ⟩) where

      module Poset = Forcing.FormulaCode.Parameters.WithConstants 𝒮 Cohen.carrier Cohen.relation Cohen.carrier K ι using ( Forces )

      value : ∀ {n} → Formula K n → S ^ n → Pt B
      value φ γ = Forcing.CohenCompletion.FromZFC.OnCardinal.Values.WithConstants.value
        𝒮 model lem κ K (λ c → Names.to-boolean (ι c)) (λ c → Names.to-boolean-valid (ι c)) φ (image γ)

      forcing-value : ∀ {n} (φ : Formula K n) (γ : S ^ n) → Named γ
        → (p : S) → ⟨ p ∈ˢ Cohen.carrier ⟩ → Poset.Forces φ γ p ≡ (principal p ≤ᴮ value φ γ)
      forcing-value φ γ named p hp = Forcing.RegularOpenValues.FromZFC.AtOrder.WithConstants.forcing-value
        𝒮 model lem Cohen.carrier Cohen.relation Cohen.carrier Cohen.order K ι constants φ γ named p (Cohen.positive p hp)

      generic-value : (U : S → hProp ℓ) → Generic Cohen.carrier Cohen.relation Cohen.carrier U
        → ∀ {n} (φ : Formula K n) (γ : S ^ n) → Named γ
        → Truth U (Poset.Forces φ γ) ≡ forward U (fst (value φ γ))
      generic-value U generic = Forcing.RegularOpenValues.FromZFC.AtOrder.WithConstants.AtGeneric.generic-value
        𝒮 model lem Cohen.carrier Cohen.relation Cohen.carrier Cohen.order K ι constants U generic
