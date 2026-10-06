{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.RegularOpenGenericBackward {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; con; _∈̇_ )
open import FOL.Semantics 𝒮 using ( module At )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.Generic 𝒮 using ( Positive; positiveFormula; Filter; Generic; GlobalDense; Truth )
open import Forcing.Definability 𝒮 using ( Defined; from-reading )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.ConditionOrder
import Forcing.Definability
import Forcing.OrdinaryOperations
import Forcing.RegularOpenRefinement
import Forcing.RegularOpenMapSyntax

open hPropView 𝒮
open At S id using ( _⊨_ )

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( hasSeparation )
  private module Refinements = Forcing.RegularOpenRefinement.FromZFC 𝒮 model lem using ( module AtOrder )
  private module Syntax = Forcing.RegularOpenMapSyntax.FromZFC 𝒮 model lem using ( module AtOrder )

  module AtOrder (P T w : S) (given : ConditionOrder P T w) where

    module Refinement = Refinements.AtOrder P T w given using ( below-member; refine-two; module Density )
    module Density = Refinement.Density
    private module Map = Syntax.AtOrder P T w given using ( common-defined; principal-defined )
    open Density using ( B; R; z; order; principal; principal-member; principal-positive
      ; principal-monotone; principal-dense; PrincipalWitness; transfer-density )
    private module Source = Forcing.ConditionOrder.AtOrder 𝒮 P T w given using ( below-refl )
    private module Target = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; below-trans )
    private module DefinedTarget = Forcing.Definability.AtOrder.WithSeparation 𝒮 B R z order Sets.hasSeparation using ( module AtGeneric )

    backward : (S → hProp ℓ) → S → hProp ℓ
    backward U p = Positive P w p ⊓ U (principal p)

    module FromGeneric (U : S → hProp ℓ) (generic : Generic B R z U) where

      private module G = Generic generic using ( directed; inhabited; proper; upward )
      private module Decisions = DefinedTarget.AtGeneric lem U generic using ( generic-pick )

      preimage : S → hProp ℓ
      preimage = backward U

      abstract
        lift-meeting : (D : S → hProp ℓ) → Defined D
          → ((p : S) → ⟨ Positive P w p ⟩ → ⟨ ∃[ q ∶ S ] Below P T w q p ⊓ D q ⟩)
          → ⟨ Truth U (PrincipalWitness D) ⟩
        lift-meeting D definition dense = rec₁ ⟨ Truth U (PrincipalWitness D) ⟩isProp
          (λ { (u , hu) → Decisions.generic-pick (PrincipalWitness D) (Map.principal-defined D definition)
            u hu (transfer-density D dense u) }) G.inhabited

        decode-meeting : (D : S → hProp ℓ) → ⟨ Truth U (PrincipalWitness D) ⟩
          → ⟨ Truth preimage D ⟩
        decode-meeting D = rec₁ ⟨ Truth preimage D ⟩isProp
          (λ { (u , hu , witness) → map₁ (λ { (p , hp , equal , body) → p ,
            (hp , subst (λ v → ⟨ U v ⟩) (equality-reflects u (principal p) equal) hu) , body }) witness })

        preimage-inhabited : ⟨ ∃[ p ∶ S ] preimage p ⟩
        preimage-inhabited = map₁ (λ { (p , hp , body) → p , hp })
          (decode-meeting (Positive P w) (lift-meeting (Positive P w)
            (from-reading (Positive P w) (positiveFormula P w) (λ p → refl))
            (λ p hp → ∣ p , Source.below-refl p (fst hp) (snd hp) , hp ∣₁)))

        preimage-upward : (p q : S) → ⟨ preimage p ⟩ → ⟨ Positive P w q ⟩
          → ⟨ Entry p q T ⟩ → ⟨ preimage q ⟩
        preimage-upward p q (hp , accepted) hq below = hq ,
          G.upward (principal p) (principal q) accepted (principal-positive q hq)
            (snd (snd (principal-monotone p q hp hq below)))

        common-density : (p q u : S) → ⟨ Positive P w p ⟩ → ⟨ Positive P w q ⟩
          → ⟨ Below B R z u (principal p) ⟩ → ⟨ Below B R z u (principal q) ⟩
          → ⟨ Target.Dense (PrincipalWitness (λ r → Below P T w r p ⊓ Below P T w r q)) u ⟩
        common-density p q u hp hq hup huq v hv = map₁
          (λ { (r , hrp , hrq , hrv) → principal r , hrv ,
            ∣ r , (fst hrp , fst (snd hrp)) , equality-realizes (principal r) (principal r) refl , hrp , hrq ∣₁ })
          (Refinement.refine-two p q v hp hq
            (Target.below-trans (principal p) u v (principal-member p) hv hup)
            (Target.below-trans (principal q) u v (principal-member q) hv huq))

        preimage-directed : (p q : S) → ⟨ preimage p ⟩ → ⟨ preimage q ⟩
          → ⟨ ∃[ r ∶ S ] preimage r ⊓ (Below P T w r p ⊓ Below P T w r q) ⟩
        preimage-directed p q (hp , acceptedP) (hq , acceptedQ) = rec₁ ⟨ goal ⟩isProp
          (λ { (u , hu , hup , huq) → decode-meeting common
            (Decisions.generic-pick (PrincipalWitness common) (Map.principal-defined common (Map.common-defined p q))
              u hu (common-density p q u hp hq hup huq)) })
          (G.directed (principal p) (principal q) acceptedP acceptedQ)
          where
          common : S → hProp ℓ
          common = λ r → Below P T w r p ⊓ Below P T w r q
          goal : hProp ℓ
          goal = Truth preimage common

        preimage-meets : (D : S) → ⟨ GlobalDense P T w D ⟩
          → ⟨ ∃[ p ∶ S ] preimage p ⊓ (p ∈ˢ D) ⟩
        preimage-meets D dense = decode-meeting (λ p → p ∈ˢ D)
          (lift-meeting (λ p → p ∈ˢ D) (from-reading (λ p → p ∈ˢ D)
            (var zero ∈̇ con D) (λ p → refl)) dense)

      preimage-filter : Filter P T w preimage
      preimage-filter = record
        { inhabited = preimage-inhabited
        ; proper = λ p → fst
        ; upward = preimage-upward
        ; directed = preimage-directed
        }

      preimage-generic : Generic P T w preimage
      preimage-generic = record { filter = preimage-filter ; meets = preimage-meets }

      abstract
        local-principal : (u : S) → ⟨ U u ⟩ → ⟨ Truth preimage (λ p → p ∈ˢ u) ⟩
        local-principal u hu = decode-meeting (λ p → p ∈ˢ u)
          (Decisions.generic-pick (PrincipalWitness (λ p → p ∈ˢ u))
            (Map.principal-defined (λ p → p ∈ˢ u)
              (from-reading (λ p → p ∈ˢ u) (var zero ∈̇ con u) (λ p → refl)))
            u hu (λ v hv → map₁ (λ { (p , hp , hpv) → principal p , hpv ,
              ∣ p , hp , equality-realizes (principal p) (principal p) refl ,
                Refinement.below-member p u hp
                  (Target.below-trans u v (principal p) (fst (G.proper u hu)) hpv hv) ∣₁ })
              (principal-dense v (fst hv , fst (snd hv)))))
