{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.RegularOpenGenericForward {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _∧̇_; ∃̇_ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; unary; unary-reading )
open import Forcing.AtomicSyntax 𝒮 using ( Below; belowAt )
open import Forcing.Generic 𝒮 using ( Positive; Filter; Generic; GlobalDense; Truth )
open import Forcing.Definability 𝒮 using ( from-reading )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.ConditionOrder
import Forcing.Definability
import Forcing.OrdinaryOperations
import Forcing.RegularOpenRefinement

open hPropView 𝒮
open At S id using ( _⊨_ )

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( hasSeparation )
  private module Refinements = Forcing.RegularOpenRefinement.FromZFC 𝒮 model lem using ( module AtOrder )

  module AtOrder (P T w : S) (given : ConditionOrder P T w) where

    module Refinement = Refinements.AtOrder P T w given using ( below-member; member-below; refine; module Density )
    module Density = Refinement.Density
    module Completion = Density.Completion
    module Algebra = Completion.Algebra using ( bottom-empty; complement; complete; lattice; regular; bottom )
    private module Classical = Completion.WithClassical lem using ( regularize-dense )
    open Density using ( B; R; z; order; principal; principal-member; principal-positive; reading )
    private module Source = Forcing.ConditionOrder.AtOrder 𝒮 P T w given
    private module Target = Forcing.ConditionOrder.AtOrder 𝒮 B R z order
    private module DefinedSource = Forcing.Definability.AtOrder.WithSeparation 𝒮 P T w given Sets.hasSeparation using ( module AtGeneric )

    forward : (S → hProp ℓ) → S → hProp ℓ
    forward U u = (u ∈ˢ B) ⊓ Truth U (λ p → p ∈ˢ u)

    liftedFormula : S → Formula S 1
    liftedFormula D = ∃̇ ((var zero ∈̇ con B) ∧̇
      ((var zero ∈̇ con D) ∧̇ (var (suc zero) ∈̇ var zero)))

    Lifted : S → S → hProp ℓ
    Lifted D p = ∃[ u ∶ S ] (u ∈ˢ B) ⊓ ((u ∈ˢ D) ⊓ (p ∈ˢ u))

    lifted-reading : (D p : S) → ((p ∷ []) ⊨ liftedFormula D) ≡ Lifted D p
    lifted-reading D p = refl

    lifted : S → S
    lifted D = ℩ (Sets.hasSeparation P (liftedFormula D))

    lifted-member : (D p : S) → (p ∈ˢ lifted D) ≡ ((p ∈ˢ P) ⊓ Lifted D p)
    lifted-member D p = ℩-spec (Sets.hasSeparation P (liftedFormula D)) p

    abstract
      lifted-dense : (D : S) → ⟨ GlobalDense B R z D ⟩ → ⟨ GlobalDense P T w (lifted D) ⟩
      lifted-dense D dense p hp = rec₁ ⟨ goal ⟩isProp
        (λ { (u , hu , hD) → map₁ (λ { (q , hqp , hqu) → q , hqp ,
          subst ⟨_⟩ (sym (lifted-member D q)) (fst hqp ,
            ∣ u , fst hu , hD , Refinement.below-member q u (fst hqp , fst (snd hqp)) hqu ∣₁) })
          (Refinement.refine p u hp hu) }) (dense (principal p) (principal-positive p hp))
        where
        goal : hProp ℓ
        goal = ∃[ q ∶ S ] Below P T w q p ⊓ (q ∈ˢ lifted D)

    module FromGeneric (U : S → hProp ℓ) (generic : Generic P T w U) where

      private module G = Generic generic using ( directed; inhabited; meets; proper; upward )
      private module Decisions = DefinedSource.AtGeneric lem U generic using ( generic-pick )

      image : S → hProp ℓ
      image = forward U

      abstract
        image-proper : (u : S) → ⟨ image u ⟩ → ⟨ Positive B z u ⟩
        image-proper u (hu , witness) = hu , λ equal → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
          (λ { (p , hp , member) → Algebra.bottom-empty p
            (subst (λ v → ⟨ p ∈ˢ v ⟩) (equality-reflects u z equal) member) }) witness

        image-inhabited : ⟨ ∃[ u ∶ S ] image u ⟩
        image-inhabited = map₁ (λ { (p , hp) → principal p , principal-member p ,
          ∣ p , hp , Completion.principal-self p (G.proper p hp) ∣₁ }) G.inhabited

        image-upward : (u v : S) → ⟨ image u ⟩ → ⟨ Positive B z v ⟩
          → ⟨ Entry u v R ⟩ → ⟨ image v ⟩
        image-upward u v (hu , witness) hv bound = fst hv ,
          map₁ (λ { (p , hp , member) → p , hp ,
            snd (snd (subst ⟨_⟩ (reading u v) bound)) p member }) witness

        image-directed : (u v : S) → ⟨ image u ⟩ → ⟨ image v ⟩
          → ⟨ ∃[ r ∶ S ] image r ⊓ (Below B R z r u ⊓ Below B R z r v) ⟩
        image-directed u v (hu , left) (hv , right) = rec₁ ⟨ goal ⟩isProp
          (λ { (p , hp , hpu) → rec₁ ⟨ goal ⟩isProp (λ { (q , hq , hqv) →
            map₁ (λ { (r , hr , hrp , hrq) → principal r ,
              (principal-member r , ∣ r , hr , Completion.principal-self r (G.proper r hr) ∣₁) ,
              Refinement.member-below r u (G.proper r hr) hu
                (fst (Algebra.regular (u , hu)) p r (fst (G.proper p hp)) hrp hpu) ,
              Refinement.member-below r v (G.proper r hr) hv
                (fst (Algebra.regular (v , hv)) q r (fst (G.proper q hq)) hrq hqv) })
              (G.directed p q hp hq) }) right }) left
          where
          goal : hProp ℓ
          goal = ∃[ r ∶ S ] image r ⊓ (Below B R z r u ⊓ Below B R z r v)

        image-meets : (D : S) → ⟨ GlobalDense B R z D ⟩
          → ⟨ ∃[ u ∶ S ] image u ⊓ (u ∈ˢ D) ⟩
        image-meets D dense = rec₁ ⟨ goal ⟩isProp
          (λ { (p , hp , member) → map₁ (λ { (u , hu , hD , hpu) → u ,
            (hu , ∣ p , hp , hpu ∣₁) , hD }) (snd (subst ⟨_⟩ (lifted-member D p) member)) })
          (G.meets (lifted D) (lifted-dense D dense))
          where
          goal : hProp ℓ
          goal = ∃[ u ∶ S ] image u ⊓ (u ∈ˢ D)

      image-filter : Filter B R z image
      image-filter = record
        { inhabited = image-inhabited
        ; proper = image-proper
        ; upward = image-upward
        ; directed = image-directed
        }

      image-generic : Generic B R z image
      image-generic = record { filter = image-filter ; meets = image-meets }

      private
        coneSchema : Formula S 5
        coneSchema = belowAt (suc (suc (suc (suc zero)))) (suc (suc (suc zero)))
          (suc (suc zero)) zero (suc zero)

        coneFormula : S → Formula S 1
        coneFormula p = unary coneSchema (p ∷ w ∷ T ∷ P ∷ [])

        cone-reading : (p r : S) → ((r ∷ []) ⊨ coneFormula p) ≡ Below P T w r p
        cone-reading p r = unary-reading coneSchema (p ∷ w ∷ T ∷ P ∷ []) r

      abstract
        principal-agreement : (p : S) → ⟨ Positive P w p ⟩ → image (principal p) ≡ U p
        principal-agreement p hp = ⇔toPath recover
          (λ member → principal-member p , ∣ p , member , Completion.principal-self p hp ∣₁)
          where
          recover : ⟨ image (principal p) ⟩ → ⟨ U p ⟩
          recover (bound , witness) = rec₁ ⟨ U p ⟩isProp
            (λ { (q , hq , member) → rec₁ ⟨ U p ⟩isProp
              (λ { (r , hr , hrp) → G.upward r p hr hp (snd (snd hrp)) })
              (Decisions.generic-pick (λ r → Below P T w r p)
                (from-reading (λ r → Below P T w r p) (coneFormula p) (cone-reading p)) q hq
                (Classical.regularize-dense (λ r → Below P T w r p) q
                  (snd (subst ⟨_⟩ (Completion.principal-reading p q) member)))) }) witness
