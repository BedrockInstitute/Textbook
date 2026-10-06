{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.RegularOpenGenericCorrespondence {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Forcing.Generic 𝒮 using ( Positive; Generic )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.RegularOpenGenericForward
import Forcing.RegularOpenGenericBackward

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects )
  private module Forward = Forcing.RegularOpenGenericForward.FromZFC 𝒮 model lem using ( module AtOrder )
  private module Backward = Forcing.RegularOpenGenericBackward.FromZFC 𝒮 model lem using ( module AtOrder )

  module AtOrder (P T w : S) (given : ConditionOrder P T w) where

    private module Image = Forward.AtOrder P T w given using ( forward; module Algebra; module Density; module FromGeneric; module Refinement )
    private module Preimage = Backward.AtOrder P T w given using ( backward; module FromGeneric )
    module Density = Image.Density using ( B; R; order; principal; principal-member; z; module Completion )
    open Density public using ( B; R; z; order; principal )
    open Image public using ( forward )
    open Preimage public using ( backward )

    to-generic : (U : S → hProp ℓ) → Generic P T w U → Generic B R z (forward U)
    to-generic U generic = Image.FromGeneric.image-generic U generic

    from-generic : (U : S → hProp ℓ) → Generic B R z U → Generic P T w (backward U)
    from-generic U generic = Preimage.FromGeneric.preimage-generic U generic

    abstract
      source-roundtrip : (U : S → hProp ℓ) (generic : Generic P T w U)
        → backward (forward U) ≡ U
      source-roundtrip U generic = funExt (λ p → ⇔toPath
        (λ { (hp , accepted) → subst ⟨_⟩ (Image.FromGeneric.principal-agreement U generic p hp) accepted })
        (λ accepted → let hp = Generic.proper generic p accepted
          in hp , subst ⟨_⟩ (sym (Image.FromGeneric.principal-agreement U generic p hp)) accepted))

      target-roundtrip : (U : S → hProp ℓ) (generic : Generic B R z U)
        → forward (backward U) ≡ U
      target-roundtrip U generic = funExt (λ u → ⇔toPath
        (recover u)
        (λ accepted → fst (Generic.proper generic u accepted) ,
          Preimage.FromGeneric.local-principal U generic u accepted))
        where
        recover : (u : S) → ⟨ forward (backward U) u ⟩ → ⟨ U u ⟩
        recover u (hu , witness) = rec₁ ⟨ U u ⟩isProp
          (λ { (p , (hp , accepted) , member) → Generic.upward generic (principal p) u accepted
            (hu , λ equal → Image.Algebra.bottom-empty p
              (subst (λ v → ⟨ p ∈ˢ v ⟩) (equality-reflects u z equal) member))
            (snd (snd (Image.Refinement.member-below p u hp hu member))) }) witness
