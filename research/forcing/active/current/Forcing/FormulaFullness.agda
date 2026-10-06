{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.FormulaFullness {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Lattice; Complement; CodedComplete )
import Forcing.FormulaFullnessConstruction
import Forcing.OrdinaryOperations
import Forcing.OrdinaryWellOrder

open hPropView 𝒮 using ( S; _∈ˢ_ )

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional; hasPair; hasSeparation; hasUnion; hasPower; hasCollection )

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    module WithConstants {κ} (K : Type κ) (ι : K → S) (constants : (c : K) → ⟨ Name B (ι c) ⟩) where

      private module Formulas = Forcing.FormulaFullnessConstruction.WithOperations.AtAlgebra.WithConstants 𝒮
                (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model)
                Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower
                lem B L Cm Kc R reading K ι constants using ( Fullness )
      private module Supplied = Forcing.FormulaFullnessConstruction.WithOperations.AtAlgebra.WithConstants.WithWitnesses 𝒮
                (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model)
                Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower
                lem B L Cm Kc R reading K ι constants Sets.hasCollection
                (Forcing.OrdinaryWellOrder.FromZFC.hasWellOrder 𝒮 model lem) using ( fullness )
      open Formulas public using ( Fullness )
      open Supplied public using ( fullness )
