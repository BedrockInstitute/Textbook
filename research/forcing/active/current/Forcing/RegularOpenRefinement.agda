{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.RegularOpenRefinement {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.ConditionOrder
import Forcing.RegularOpenDensity

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module Densities = Forcing.RegularOpenDensity.FromZFC 𝒮 model lem using ( module AtOrder )

  module AtOrder (P T w : S) (given : ConditionOrder P T w) where

    module Density = Densities.AtOrder P T w given
    module Completion = Density.Completion
    open Density using ( B; R; z; order; principal; principal-member; principal-positive
      ; principal-below; principal-monotone; principal-dense; compatible-from-below; reading )
    private module Source = Forcing.ConditionOrder.AtOrder 𝒮 P T w given using ( below-trans )
    private module Target = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( below-refl; below-trans )

    below-subset : (u v : S) → ⟨ Below B R z u v ⟩ → ⟨ u ⊆ˢ v ⟩
    below-subset u v h = snd (snd (subst ⟨_⟩ (reading u v) (snd (snd h))))

    below-member : (p u : S) → ⟨ Positive P w p ⟩
      → ⟨ Below B R z (principal p) u ⟩ → ⟨ p ∈ˢ u ⟩
    below-member p u hp bound = below-subset (principal p) u bound p (Completion.principal-self p hp)

    member-below : (p u : S) → ⟨ Positive P w p ⟩ → ⟨ u ∈ˢ B ⟩
      → ⟨ p ∈ˢ u ⟩ → ⟨ Below B R z (principal p) u ⟩
    member-below p u hp hu member = principal-below p u hp hu
      (subst ⟨_⟩ (sym (Completion.principal-bound p hp (u , hu))) member)

    abstract
      refine : (p u : S) → ⟨ Positive P w p ⟩ → ⟨ Below B R z u (principal p) ⟩
        → ⟨ ∃[ q ∶ S ] Below P T w q p ⊓ Below B R z (principal q) u ⟩
      refine p u hp hu = rec₁ ⟨ goal ⟩isProp
        (λ { (q , hq , hqu) → map₁ (λ { (r , hrp , hrq) → r , hrp ,
          Target.below-trans u (principal q) (principal r) (fst hu)
            (principal-monotone r q (fst hrq , fst (snd hrq)) hq (snd (snd hrq))) hqu })
          (compatible-from-below p q (principal q) hp hq
            (Target.below-trans (principal p) u (principal q) (principal-member p) hqu hu)
            (Target.below-refl (principal q) (fst (principal-positive q hq)) (snd (principal-positive q hq)))) })
        (principal-dense u (fst hu , fst (snd hu)))
        where
        goal : hProp ℓ
        goal = ∃[ q ∶ S ] Below P T w q p ⊓ Below B R z (principal q) u

      refine-two : (p q u : S) → ⟨ Positive P w p ⟩ → ⟨ Positive P w q ⟩
        → ⟨ Below B R z u (principal p) ⟩ → ⟨ Below B R z u (principal q) ⟩
        → ⟨ ∃[ r ∶ S ] Below P T w r p ⊓ (Below P T w r q ⊓ Below B R z (principal r) u) ⟩
      refine-two p q u hp hq hup huq = rec₁ ⟨ goal ⟩isProp
        (λ { (r , hrp , hru) → map₁ (λ { (s , hsr , hsq) → s ,
          Source.below-trans p r s (fst hp) hsr hrp , hsq ,
          Target.below-trans u (principal r) (principal s) (fst hup)
            (principal-monotone s r (fst hsr , fst (snd hsr))
              (fst hrp , fst (snd hrp)) (snd (snd hsr))) hru })
          (compatible-from-below r q (principal r) (fst hrp , fst (snd hrp)) hq
            (Target.below-refl (principal r) (principal-member r)
              (snd (principal-positive r (fst hrp , fst (snd hrp)))))
            (Target.below-trans (principal q) u (principal r) (principal-member q) hru huq)) })
        (refine p u hp hup)
        where
        goal : hProp ℓ
        goal = ∃[ r ∶ S ] Below P T w r p ⊓ (Below P T w r q ⊓ Below B R z (principal r) u)
