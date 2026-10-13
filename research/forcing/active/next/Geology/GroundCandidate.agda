{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Geology.GroundCandidate {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; KPair )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic )
open import Forcing.FunctionSyntax 𝒮 using ( Injection; CardinalLE )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinal-transitive )
open import Forcing.WellOrder 𝒮 using ( WellOrder )
open import Forcing.OrderTypeSyntax 𝒮 using ( Collapse; OrderType )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Geology.Relations 𝒮 using ( PairsOver )
import FOL.ZFModel
import Forcing.Coding
import Forcing.FunctionSyntax
import Forcing.OrdinalSyntax
import Forcing.WellOrder
import Forcing.OrderTypeSyntax
import Forcing.HartogsSyntax
import Forcing.OrdinaryOrdinals
import Forcing.OrdinaryOperations
import Forcing.OrdinaryCardinals
import Forcing.OrdinaryHartogs
import Forcing.OrdinaryNaturals
import Forcing.SetFunctions
import Forcing.ProductBounds
import Forcing.GraphOperations
import Forcing.WellOrderCollapse
import Forcing.OrderTypeFunctions
import Forcing.GroundFunctions
import Forcing.CCCSetCover
import Forcing.RecursionSyntax
import Geology.PairProperties
import Geology.Relations
import Geology.BoundedSets
import Forcing.GroundHierarchy
import Geology.GroundReflect
import Geology.GroundClosure
import Geology.SmallForcing
import Geology.SmallApproximation
import Geology.Operations
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Hierarchy = Forcing.GroundHierarchy.FromZFC 𝒮 model describes using ( module OnOrdinal )
  private module Ops = Geology.Operations.FromZFC 𝒮 model describes using ( cartesian; cartesian-reading; meet; meet-law; meet-below )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromZFC 𝒮 model describes using ( member-ordinal; trichotomy )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasPair; hasPower; hasSeparation; hasUnion )
  private module Graphs = Forcing.GraphOperations.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( union; union-reading )
  private module Cards = Forcing.OrdinaryCardinals.FromZFC 𝒮 model describes using ( compose-le; order-injection )
  private module Functions = Forcing.SetFunctions.FromZFC 𝒮 model describes using ( inclusion; entry-bounds )
  private module Products = Forcing.ProductBounds.FromZFC 𝒮 model describes using ( product-bound )
  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model describes using ( ω; successor )
  private module Collapses = Forcing.WellOrderCollapse.FromZFC 𝒮 model describes using ( module On )
  private module Types = Forcing.OrderTypeFunctions.FromZFC 𝒮 model describes using ( inverse-injection )
  private module Closures = Geology.GroundClosure.FromZFC 𝒮 model describes using ( module AtGeneric )
  private module Smalls = Geology.SmallForcing.FromZFC 𝒮 model describes using ( module AtGeneric )
  private module Reflections = Geology.GroundReflect.FromZFC 𝒮 model describes using ( module AtGeneric )
  private module Covers = Forcing.CCCSetCover.FromZFC 𝒮 model describes using ( module AtGeneric )
  private module Approximations = Geology.SmallApproximation.FromZFC 𝒮 model describes using ( module AtGeneric )

  private
    power : S → S
    power a = FOL.ZFModel.℩ 𝒮 stableTruth (Sets.hasPower a)

    power-reading : (a x : S) → (x ∈ˢ power a) ≡ (x ⊆ˢ a)
    power-reading a = FOL.ZFModel.℩-spec 𝒮 stableTruth (Sets.hasPower a)

    pairSet : S → S → S
    pairSet a c = FOL.ZFModel.℩ 𝒮 stableTruth (Sets.hasPair a c)

    pairSet-reading : (a c x : S) → (x ∈ˢ pairSet a c) ≡ ((x ≈ˢ a) ∨̄ (x ≈ˢ c))
    pairSet-reading a c = FOL.ZFModel.℩-spec 𝒮 stableTruth (Sets.hasPair a c)

  subsetsOf : S → S
  subsetsOf δ = Graphs.union (pairSet (power δ) (power (Ops.cartesian δ δ)))

  subsetsOf-reading : (δ y : S) → (y ∈ˢ subsetsOf δ) ≡ ((y ⊆ˢ δ) ∨̄ (y ⊆ˢ Ops.cartesian δ δ))
  subsetsOf-reading δ y = Graphs.union-reading _ y ∙ Ω♯≡
    (rec¬¬ ((y ⊆ˢ δ) ∨̄ (y ⊆ˢ Ops.cartesian δ δ))
      (λ { (q , hq , yq) → map¬¬
        (λ { (inl same) → inl (subst ⟨_⟩♯ (power-reading δ y) (subst (λ w → ⟨ y ∈ˢ w ⟩♯) (equality-reflects q _ same) yq))
           ; (inr same) → inr (subst ⟨_⟩♯ (power-reading _ y) (subst (λ w → ⟨ y ∈ˢ w ⟩♯) (equality-reflects q _ same) yq)) })
        (subst ⟨_⟩♯ (pairSet-reading _ _ q) hq) }))
    (rec¬¬ (∃̄[ q ∶ S ] (q ∈ˢ pairSet (power δ) (power (Ops.cartesian δ δ))) ∧̃ (y ∈ˢ q))
      (λ { (inl sub) → ∣ power δ , subst ⟨_⟩♯ (sym (pairSet-reading _ _ _)) ∣ inl (equality-realizes _ _ refl) ∣¬¬ ,
             subst ⟨_⟩♯ (sym (power-reading δ y)) sub ∣¬¬
         ; (inr sub) → ∣ power (Ops.cartesian δ δ) , subst ⟨_⟩♯ (sym (pairSet-reading _ _ _)) ∣ inr (equality-realizes _ _ refl) ∣¬¬ ,
             subst ⟨_⟩♯ (sym (power-reading _ y)) sub ∣¬¬ }))

  module AtGeneric (B R z : S) (order : ConditionOrder B R z)
    (U : S → Ω♯ (ℓ-suc ℓ)) (generic : Generic B R z U) where

    private module Reflection = Reflections.AtGeneric B R z order U generic using ( module V; module VC; module AtBase; module Truth; 𝒱 )
    private module Closure = Closures.AtGeneric B R z order U generic using ( module AtBase; module VR; module VP )
    private module Small = Smalls.AtGeneric B R z order U generic using ( module AtBase; Vmodel )
    private module Cover = Covers.AtGeneric B R z order U generic using ( module AtBase )
    private module Approximation = Approximations.AtGeneric B R z order U generic using ( module AtBase )
    open Reflection using ( module V; module VC )
    module VB = Geology.BoundedSets Reflection.𝒱 using ( Base )
    module VRel = Geology.Relations Reflection.𝒱 using ( Closed; PairsOver; SubsetAgreement; SuccessorWitnesses; CollapseClosed )
    module VPair = Geology.PairProperties Reflection.𝒱 using ( Cover; Approximation; Small; SmallIn; Bounded; Intersection )
    module VF = Forcing.FunctionSyntax Reflection.𝒱 using ( Injection; CardinalLE )
    module VW = Forcing.WellOrder Reflection.𝒱 using ( WellOrder )
    module VT = Forcing.OrderTypeSyntax Reflection.𝒱 using ( Collapse; Body )
    module VS = FOL.ZFModel Reflection.𝒱 stableTruth using ( _⊆ˢ_ )
    private module VCards = Forcing.OrdinaryCardinals.FromZFC Reflection.𝒱 Small.Vmodel Reflection.Truth.describesQ using ( compose-le )
    private module VHart = Forcing.OrdinaryHartogs.FromZFC Reflection.𝒱 Small.Vmodel Reflection.Truth.describesQ using ( not-injection )

    module AtBase (b : S) (hb : ⟨ U b ⟩♯) where

      private module Reflected = Reflection.AtBase b hb using ( module Ground; membership; ground-membership; image-member; entry-transfer; kpair-transfer; entry-reflect; kpair-reflect; subset-transfer )
      open Reflected using ( membership; image-member; entry-reflect; kpair-reflect )
      open Reflected.Ground using ( embed )
      private module Images = Forcing.GroundFunctions.WithEmbedding 𝒮 Reflection.𝒱 equality-reflects (λ x y equal → equal) (λ x y equal → equal) embed Reflected.Ground.injective Reflected.Ground.membership-reading Reflected.Ground.image-kpair using ( image-injection )

      private
        same : {v w : V.S} → ⟨ v V.≈ˢ w ⟩♯ → v ≡ w
        same e = e

        member-down : (x y : S) → ⟨ embed x V.∈ˢ embed y ⟩♯ → ⟨ x ∈ˢ y ⟩♯
        member-down x y = subst ⟨_⟩♯ (Reflected.ground-membership x y)

        entry-up : (x y F : S) → ⟨ Entry x y F ⟩♯ → ⟨ VC.Entry (embed x) (embed y) (embed F) ⟩♯
        entry-up x y F = subst ⟨_⟩♯ (sym (Reflected.entry-transfer x y F))

        entry-down : (x y F : S) → ⟨ VC.Entry (embed x) (embed y) (embed F) ⟩♯ → ⟨ Entry x y F ⟩♯
        entry-down x y F = subst ⟨_⟩♯ (Reflected.entry-transfer x y F)

        kpair-up : (p x y : S) → ⟨ KPair p x y ⟩♯ → ⟨ VC.KPair (embed p) (embed x) (embed y) ⟩♯
        kpair-up p x y = subst ⟨_⟩♯ (sym (Reflected.kpair-transfer p x y))

      module AtSetting (κ₀ : S) (ordinalκ₀ : ⟨ Ordinal κ₀ ⟩♯) (infinite : ⟨ Naturals.ω ⊆ˢ κ₀ ⟩♯)
        (size : ⟨ CardinalLE B κ₀ ⟩♯)
        (θ : S) (ordinal : ⟨ Ordinal θ ⟩♯) (F : S)
        (stages : ⟨ Hierarchy.OnOrdinal.Stages θ ordinal F ⟩♯)
        (limit : (β : S) → ⟨ β ∈ˢ θ ⟩♯ → ⟨ Naturals.successor β ∈ˢ θ ⟩♯)
        (Dθ : ⟨ Small.AtBase.Setting.D b hb κ₀ ordinalκ₀ infinite size ∈ˢ θ ⟩♯) where

        private module Setting = Small.AtBase.Setting b hb κ₀ ordinalκ₀ infinite size using ( δ; D; δ-law; D-law; κ₀∈δ; δ∈D; κ₀-square; chain; Dᵛ-law )
        private module Covering = Cover.AtBase b hb using ( set-cover )
        private module Approximating = Approximation.AtBase b hb using ( module AtName; Agrees )
        open Setting using ( δ; D )
        private module Levels = Hierarchy.OnOrdinal.AtLimit θ ordinal F stages limit using ( InV; subset; ordinal-in; cartesian-in; element )
        open Levels using ( InV )
        private module Hull = Closure.AtBase.AtHierarchy b hb θ ordinal F stages limit using ( N; in-N; from-N; images; converses; composites; memberships; intersections; restrictions )
        open Hull using ( N; in-N; from-N )

        private
          δθ : ⟨ δ ∈ˢ θ ⟩♯
          δθ = ordinal-transitive θ ordinal D Dθ δ Setting.δ∈D

          κ₀θ : ⟨ κ₀ ∈ˢ θ ⟩♯
          κ₀θ = ordinal-transitive θ ordinal δ δθ κ₀ Setting.κ₀∈δ

          below-θ : (β : S) → ⟨ β ∈ˢ θ ⟩♯ → ⟨ InV β ⟩♯
          below-θ = Levels.ordinal-in

          injection-in-N : (A C f : S) → ⟨ InV A ⟩♯ → ⟨ InV C ⟩♯ → ⟨ Injection A C f ⟩♯ → ⟨ InV f ⟩♯
          injection-in-N A C f hA hC injection = Levels.subset _ f (Levels.cartesian-in A C hA hC)
            (λ p hp → rec¬¬ (p ∈ˢ Ops.cartesian A C)
              (λ { (x , rest) → rec¬¬ (p ∈ˢ Ops.cartesian A C)
                (λ { (y , hx , hy , pair) → subst ⟨_⟩♯ (sym (Ops.cartesian-reading A C p)) ∣ x , hx , ∣ y , hy , pair ∣¬¬ ∣¬¬ })
                rest })
              (fst (fst injection) p hp))

        height : ⟨ VS._⊆ˢ_ (embed θ) N ⟩♯
        height v hv = rec¬¬ (v V.∈ˢ N)
          (λ { (β , hβ , e) → subst (λ w → ⟨ w V.∈ˢ N ⟩♯) (same e) (in-N β (below-θ β hβ)) })
          (membership θ v hv)

        witnesses : ⟨ VRel.SuccessorWitnesses N (embed δ) (embed D) ⟩♯
        witnesses v hv = rec¬¬ (Goal v) (λ { (β , hβ , e) → at β hβ e }) (membership D v hv)
          where
          Goal : V.S → Ω♯ (ℓ-suc ℓ)
          Goal w = ∃̄[ f ∶ V.S ] (f V.∈ˢ N) ∧̃ VF.Injection w (embed δ) f
          produce : (β g : S) → ⟨ β ∈ˢ D ⟩♯ → ⟨ Injection β δ g ⟩♯ → ⟨ Goal (embed β) ⟩♯
          produce β g hβ injection = ∣ embed g ,
            in-N g (injection-in-N β δ g (below-θ β (ordinal-transitive θ ordinal D Dθ β hβ)) (below-θ δ δθ) injection) ,
            Images.image-injection β δ g injection ∣¬¬
          lifted : (β : S) → ⟨ β ∈ˢ D ⟩♯ → ⟨ Goal (embed β) ⟩♯
          lifted β hβ = rec¬¬ (Goal (embed β)) (λ { (g , injection) → produce β g hβ injection })
            (fst (snd Setting.D-law β (Ordinals.member-ordinal D β (fst Setting.D-law) hβ)) hβ)
          at : (β : S) → ⟨ β ∈ˢ D ⟩♯ → ⟨ embed β V.≈ˢ v ⟩♯ → ⟨ Goal v ⟩♯
          at β hβ e = subst (λ w → ⟨ Goal w ⟩♯) (same e) (lifted β hβ)

        subsets : ⟨ VRel.SubsetAgreement N (embed δ) (embed (subsetsOf δ)) ⟩♯
        subsets v which = forward , backward
          where
          forward : ⟨ v V.∈ˢ N ⟩♯ → ⟨ v V.∈ˢ embed (subsetsOf δ) ⟩♯
          forward hv = rec¬¬ (v V.∈ˢ embed (subsetsOf δ))
            (λ { (y , hy , e) → subst (λ w → ⟨ w V.∈ˢ embed (subsetsOf δ) ⟩♯) (same e)
              (image-member y (subsetsOf δ) (subst ⟨_⟩♯ (sym (subsetsOf-reading δ y))
                (map¬¬ (λ { (inl sub) → inl (subst ⟨_⟩♯ (Reflected.subset-transfer y δ)
                             (subst (λ w → ⟨ VS._⊆ˢ_ w (embed δ) ⟩♯) (sym (same e)) sub))
                         ; (inr pairs) → inr (pairs-down y (subst (λ w → ⟨ VRel.PairsOver (embed δ) w ⟩♯) (sym (same e)) pairs)) })
                  which))) })
            (from-N v hv)
            where
            pairs-down : (y : S) → ⟨ VRel.PairsOver (embed δ) (embed y) ⟩♯ → ⟨ y ⊆ˢ Ops.cartesian δ δ ⟩♯
            pairs-down y pairs p hp = rec¬¬ (p ∈ˢ Ops.cartesian δ δ)
              (λ { (x′ , rest) → rec¬¬ (p ∈ˢ Ops.cartesian δ δ)
                (λ { (y′ , hx′ , hy′ , pair) → rec¬¬ (p ∈ˢ Ops.cartesian δ δ)
                  (λ { (a , rest′) → rec¬¬ (p ∈ˢ Ops.cartesian δ δ)
                    (λ { (c , ax , cy , old) → subst ⟨_⟩♯ (sym (Ops.cartesian-reading δ δ p))
                      ∣ a , member-down a δ (subst (λ w → ⟨ w V.∈ˢ embed δ ⟩♯) (sym (same ax)) hx′) ,
                        ∣ c , member-down c δ (subst (λ w → ⟨ w V.∈ˢ embed δ ⟩♯) (sym (same cy)) hy′) , old ∣¬¬ ∣¬¬ })
                    rest′ })
                  (kpair-reflect p x′ y′ pair) })
                rest })
              (pairs (embed p) (image-member p y hp))
          backward : ⟨ v V.∈ˢ embed (subsetsOf δ) ⟩♯ → ⟨ v V.∈ˢ N ⟩♯
          backward hv = rec¬¬ (v V.∈ˢ N)
            (λ { (y , hy , e) → subst (λ w → ⟨ w V.∈ˢ N ⟩♯) (same e) (in-N y
              (rec¬¬ (InV y)
                (λ { (inl sub) → Levels.subset δ y (below-θ δ δθ) sub
                   ; (inr sub) → Levels.subset _ y (Levels.cartesian-in δ δ (below-θ δ δθ) (below-θ δ δθ)) sub })
                (subst ⟨_⟩♯ (subsetsOf-reading δ y) hy))) })
            (membership (subsetsOf δ) v hv)

        private
          small-in-N : (Y : S) → ⟨ InV Y ⟩♯ → ⟨ CardinalLE Y κ₀ ⟩♯ → ⟨ VPair.SmallIn N (embed δ) (embed Y) ⟩♯
          small-in-N Y hY bound = rec¬¬ (VPair.SmallIn N (embed δ) (embed Y)) produce bound
            where
            produce : Σ[ g ∶ S ] ⟨ Injection Y κ₀ g ⟩♯ → ⟨ VPair.SmallIn N (embed δ) (embed Y) ⟩♯
            produce (g , injection) = ∣ embed κ₀ , ∣ embed g ,
              in-N g (injection-in-N Y κ₀ g hY (below-θ κ₀ κ₀θ) injection) ,
              image-member κ₀ δ Setting.κ₀∈δ , Images.image-injection Y κ₀ g injection ∣¬¬ ∣¬¬

          below-κ₀ : (γ : S) → ⟨ γ ∈ˢ δ ⟩♯ → ⟨ CardinalLE γ κ₀ ⟩♯
          below-κ₀ γ hγ = fst (snd Setting.δ-law γ (Ordinals.member-ordinal δ γ (fst Setting.δ-law) hγ)) hγ

        cover : ⟨ VPair.Cover N (embed δ) (embed θ) ⟩♯
        cover A′ bounded small = rec¬¬ Goal at-bound bounded
          where
          Goal : Ω♯ (ℓ-suc ℓ)
          Goal = ∃̄[ C ∶ V.S ] (C V.∈ˢ N) ∧̃ (VS._⊆ˢ_ A′ C ∧̃ VPair.SmallIn N (embed δ) C)
          produce : (α γ : S) → ⟨ α ∈ˢ θ ⟩♯ → ⟨ γ ∈ˢ δ ⟩♯ → (Y : S) → ⟨ Y ⊆ˢ α ⟩♯
            → ⟨ CardinalLE Y (Ops.cartesian γ κ₀) ⟩♯ → ⟨ VS._⊆ˢ_ A′ (embed Y) ⟩♯ → ⟨ Goal ⟩♯
          produce α γ hα hγ Y Yα bound covered = ∣ embed Y , in-N Y hY , covered ,
            small-in-N Y hY (Cards.compose-le Y _ κ₀ bound
              (Cards.compose-le _ (Ops.cartesian κ₀ κ₀) κ₀
                (Products.product-bound γ κ₀ κ₀ κ₀ (below-κ₀ γ hγ) (Functions.inclusion κ₀ κ₀ (λ x hx → hx)))
                Setting.κ₀-square)) ∣¬¬
            where
            hY : ⟨ InV Y ⟩♯
            hY = Levels.subset α Y (below-θ α hα) Yα
          at-sizes : (α : S) → ⟨ α ∈ˢ θ ⟩♯ → ⟨ VS._⊆ˢ_ A′ (embed α) ⟩♯ → (γ : S) → ⟨ γ ∈ˢ δ ⟩♯
            → ⟨ VF.CardinalLE A′ (embed γ) ⟩♯ → ⟨ Goal ⟩♯
          at-sizes α hα sub γ hγ smallγ = rec¬¬ Goal
            (λ { (Y , Yα , bound , covered) → produce α γ hα hγ Y Yα bound covered })
            (Covering.set-cover κ₀ γ γ α A′ Setting.chain (Functions.inclusion γ γ (λ x hx → hx)) sub smallγ)
          at-small : (α : S) → ⟨ α ∈ˢ θ ⟩♯ → ⟨ VS._⊆ˢ_ A′ (embed α) ⟩♯ → (γ′ f′ : V.S) → ⟨ γ′ V.∈ˢ embed δ ⟩♯
            → ⟨ VF.Injection A′ γ′ f′ ⟩♯ → ⟨ Goal ⟩♯
          at-small α hα sub γ′ f′ hγ′ injection = rec¬¬ Goal
            (λ { (γ , hγ , e) → at-sizes α hα sub γ hγ
              (subst (λ w → ⟨ VF.CardinalLE A′ w ⟩♯) (sym (same e)) ∣ f′ , injection ∣¬¬) })
            (membership δ γ′ hγ′)
          at-bound : Σ[ α′ ∶ V.S ] ⟨ (α′ V.∈ˢ embed θ) ∧̃ VS._⊆ˢ_ A′ α′ ⟩♯ → ⟨ Goal ⟩♯
          at-bound (α′ , hα′ , sub′) = rec¬¬ Goal
            (λ { (α , hα , e) → rec¬¬ Goal
              (λ { (γ′ , rest) → rec¬¬ Goal
                (λ { (f′ , hγ′ , injection) → at-small α hα
                  (subst (λ w → ⟨ VS._⊆ˢ_ A′ w ⟩♯) (sym (same e)) sub′) γ′ f′ hγ′ injection })
                rest })
              small })
            (membership θ α′ hα′)

        approximation : ⟨ VPair.Approximation N (embed δ) (embed θ) ⟩♯
        approximation A′ bounded tests = rec¬¬ (A′ V.∈ˢ N) at-bound bounded
          where
          at-name : (α : S) → ⟨ α ∈ˢ θ ⟩♯ → ⟨ VS._⊆ˢ_ A′ (embed α) ⟩♯ → (f : Reflection.Truth.ValidName)
            → Reflection.Truth.value f ≡ A′ → ⟨ A′ V.∈ˢ N ⟩♯
          at-name α hα sub f named = rec¬¬ (A′ V.∈ˢ N) (λ { (a , agree) → result a agree }) Named.approximated
            where
            In : S → Ω♯ (ℓ-suc ℓ)
            In ξ = embed ξ V.∈ˢ A′
            in-value : (ξ : S) → ⟨ In ξ ⟩♯ ≡ ⟨ Reflection.Truth.membership (embed ξ) (Reflection.Truth.value f) ⟩♯
            in-value ξ = cong (λ w → ⟨ embed ξ V.∈ˢ w ⟩♯) (sym named)
            approximations : (X : S) → ⟨ X ⊆ˢ α ⟩♯ → ⟨ CardinalLE X κ₀ ⟩♯ → ⟨ ∃̄[ Z ∶ S ] Approximating.Agrees f X Z ⟩♯
            approximations X Xα bound = rec¬¬ (∃̄[ Z ∶ S ] Approximating.Agrees f X Z) found
              (tests (embed X) (in-N X hX) (small-in-N X hX bound))
              where
              hX : ⟨ InV X ⟩♯
              hX = Levels.subset α X (below-θ α hα) Xα
              agrees : (Z : S) → ⟨ VPair.Intersection A′ (embed X) (embed Z) ⟩♯ → ⟨ Approximating.Agrees f X Z ⟩♯
              agrees Z meet ξ hξ =
                (λ inside → member-down ξ Z (snd (meet (embed ξ)) (transport (sym (in-value ξ)) inside , image-member ξ X hξ))) ,
                (λ hZ → transport (in-value ξ) (fst (fst (meet (embed ξ)) (image-member ξ Z hZ))))
              found : Σ[ D′ ∶ V.S ] ⟨ (D′ V.∈ˢ N) ∧̃ VPair.Intersection A′ (embed X) D′ ⟩♯ → ⟨ ∃̄[ Z ∶ S ] Approximating.Agrees f X Z ⟩♯
              found (D′ , hD′ , meet) = map¬¬
                (λ { (Z , _ , e) → Z , agrees Z (subst (λ w → ⟨ VPair.Intersection A′ (embed X) w ⟩♯) (sym (same e)) meet) })
                (from-N D′ hD′)
            module Named = Approximating.AtName α κ₀ size f approximations using ( approximated )
            a′ : S → S
            a′ a = Ops.meet α a
            result : (a : S) → ⟨ Approximating.Agrees f α a ⟩♯ → ⟨ A′ V.∈ˢ N ⟩♯
            result a agree = subst (λ w → ⟨ w V.∈ˢ N ⟩♯) (sym equal)
              (in-N (a′ a) (Levels.subset α (a′ a) (below-θ α hα) (Ops.meet-below α a)))
              where
              forward : (v : V.S) → ⟨ v V.∈ˢ A′ ⟩♯ → ⟨ v V.∈ˢ embed (a′ a) ⟩♯
              forward v hv = rec¬¬ (v V.∈ˢ embed (a′ a))
                (λ { (ξ , hξ , e) → subst (λ w → ⟨ w V.∈ˢ embed (a′ a) ⟩♯) (same e)
                  (image-member ξ (a′ a) (snd (Ops.meet-law α a ξ)
                    (hξ , fst (agree ξ hξ) (transport (in-value ξ) (subst (λ w → ⟨ w V.∈ˢ A′ ⟩♯) (sym (same e)) hv))))) })
                (membership α v (sub v hv))
              backward : (v : V.S) → ⟨ v V.∈ˢ embed (a′ a) ⟩♯ → ⟨ v V.∈ˢ A′ ⟩♯
              backward v hv = rec¬¬ (v V.∈ˢ A′)
                (λ { (ξ , hξ , e) → let (hα′ , ha) = fst (Ops.meet-law α a ξ) hξ in
                  subst (λ w → ⟨ w V.∈ˢ A′ ⟩♯) (same e) (transport (sym (in-value ξ)) (snd (agree ξ hα′) ha)) })
                (membership (a′ a) v hv)
              equal : A′ ≡ embed (a′ a)
              equal = Reflection.Truth.extensional A′ (embed (a′ a)) (λ v → Ω♯≡ (forward v) (backward v))
          at-bound : Σ[ α′ ∶ V.S ] ⟨ (α′ V.∈ˢ embed θ) ∧̃ VS._⊆ˢ_ A′ α′ ⟩♯ → ⟨ A′ V.∈ˢ N ⟩♯
          at-bound (α′ , hα′ , sub′) = rec¬¬ (A′ V.∈ˢ N)
            (λ { (α , hα , e) → rec¬¬ (A′ V.∈ˢ N)
              (λ { (f , named) → at-name α hα (subst (λ w → ⟨ VS._⊆ˢ_ A′ w ⟩♯) (sym (same e)) sub′) f named })
              (Reflection.Truth.representative A′) })
            (membership θ α′ hα′)

        private
          reflect-order : (X W : S) → ⟨ VW.WellOrder (embed X) (embed W) ⟩♯ → ⟨ WellOrder X W ⟩♯
          reflect-order X W (irreflexive , transitive , comparable , minimum) =
            (λ x hx entry → irreflexive (embed x) (image-member x X hx) (entry-up x x W entry)) ,
            (λ x hx y hy v hv xy yv → entry-down x v W (transitive (embed x) (image-member x X hx)
              (embed y) (image-member y X hy) (embed v) (image-member v X hv) (entry-up x y W xy) (entry-up y v W yv))) ,
            (λ x hx y hy → map¬¬ compare (comparable (embed x) (image-member x X hx) (embed y) (image-member y X hy))) ,
            least
            where
            compare : {x y : S} → ⟨ embed x V.≈ˢ embed y ⟩♯ ⊎ ⟨ VC.Entry (embed x) (embed y) (embed W) ∨̄ VC.Entry (embed y) (embed x) (embed W) ⟩♯
              → ⟨ x ≈ˢ y ⟩♯ ⊎ ⟨ Entry x y W ∨̄ Entry y x W ⟩♯
            compare {x} {y} (inl e) = inl (equality-realizes x y (Reflected.Ground.injective x y (same e)))
            compare {x} {y} (inr r) = inr (map¬¬ (λ { (inl xy) → inl (entry-down x y W xy) ; (inr yx) → inr (entry-down y x W yx) }) r)
            Least : S → Ω♯ (ℓ-suc ℓ)
            Least Y = ∃̄[ m ∶ S ] (m ∈ˢ Y) ∧̃ (∀̃[ y ∶ S ] (y ∈ˢ Y) ⇒̃ (Entry y m W ⇒̃ ⊥̃))
            pick : (Y : S) → (v : V.S) → ⟨ v V.∈ˢ embed Y ⟩♯
              → ⟨ ∀̃[ y′ ∶ V.S ] (y′ V.∈ˢ embed Y) ⇒̃ (VC.Entry y′ v (embed W) ⇒̃ ⊥̃) ⟩♯ → ⟨ Least Y ⟩♯
            pick Y v hv bottom = map¬¬
              (λ { (m , hm , e) → m , hm , λ y hy entry → bottom (embed y) (image-member y Y hy)
                (subst (λ w → ⟨ VC.Entry (embed y) w (embed W) ⟩♯) (same e) (entry-up y m W entry)) })
              (membership Y v hv)
            least : ⟨ Forcing.WellOrder.Minimum 𝒮 X W ⟩♯
            least Y (sub , inhabited) = rec¬¬ (Least Y)
              (λ { (v , hv , bottom) → pick Y v hv bottom })
              (minimum (embed Y) (subst ⟨_⟩♯ (sym (Reflected.subset-transfer Y X)) sub ,
                map¬¬ (λ { (y , hy) → embed y , image-member y Y hy }) inhabited))

          type-bound : (X W γ : S) → ⟨ WellOrder X W ⟩♯ → ⟨ OrderType X W γ ⟩♯
            → ⟨ VF.CardinalLE (embed X) (embed δ) ⟩♯ → ⟨ γ ∈ˢ D ⟩♯
          type-bound X W γ order type small = rec¬¬ (γ ∈ˢ D)
            (λ { (inl same′) → absurd (impossible ∣ inl (equality-realizes D γ (sym (equality-reflects γ D same′))) ∣¬¬)
               ; (inr rest) → rec¬¬ (γ ∈ˢ D)
                 (λ { (inl below) → below ; (inr above) → absurd (impossible ∣ inr above ∣¬¬) }) rest })
            (Ordinals.trichotomy γ D (fst type) (fst Setting.D-law))
            where
            absurd : ∀ {ℓa} {A : Type ℓa} → ⟨ ⊥̃ {ℓ} ⟩♯ → A
            absurd = ⊥*-rec
            impossible : ⟨ (D ≈ˢ γ) ∨̄ (D ∈ˢ γ) ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
            impossible order′ = rec¬¬ ⊥̃
              (λ { (h , injection) → VHart.not-injection (embed D) (embed δ) Setting.Dᵛ-law
                (VCards.compose-le (embed D) (embed X) (embed δ) ∣ embed h , Images.image-injection D X h injection ∣¬¬ small) })
              (Cards.compose-le D γ X (Cards.order-injection D γ (fst type) order′)
                (Types.inverse-injection X W γ X order (λ x hx → hx) type))

        collapses : ⟨ VRel.CollapseClosed N (embed δ) ⟩♯
        collapses X′ W′ hX hW order′ small′ = rec¬¬ (Goal X′ W′)
          (λ { (X , hXV , eX) → rec¬¬ (Goal X′ W′)
            (λ { (W , hWV , eW) → subst (λ w → ⟨ Goal w W′ ⟩♯) (same eX) (subst (λ w → ⟨ Goal (embed X) w ⟩♯) (same eW)
              (at X W hXV hWV (subst (λ w → ⟨ VW.WellOrder (embed X) w ⟩♯) (sym (same eW)) (subst (λ w → ⟨ VW.WellOrder w W′ ⟩♯) (sym (same eX)) order′))
                (subst (λ w → ⟨ VF.CardinalLE w (embed δ) ⟩♯) (sym (same eX)) small′))) })
            (from-N W′ hW) })
          (from-N X′ hX)
          where
          Goal : V.S → V.S → Ω♯ (ℓ-suc ℓ)
          Goal u w = ∃̄[ c ∶ V.S ] (c V.∈ˢ N) ∧̃ VT.Collapse u w c
          produce : (X W γ c : S) → ⟨ InV X ⟩♯ → ⟨ γ ∈ˢ D ⟩♯ → ⟨ Collapse X W c ⟩♯
            → ⟨ Forcing.OrderTypeSyntax.Range 𝒮 γ c ⟩♯ → ⟨ Goal (embed X) (embed W) ⟩♯
          produce X W γ c hX hγ col range = ∣ embed c , in-N c hc , Closure.AtBase.collapse-up b hb X W c col ∣¬¬
            where
            hγθ : ⟨ InV γ ⟩♯
            hγθ = below-θ γ (ordinal-transitive θ ordinal D Dθ γ hγ)
            hc : ⟨ InV c ⟩♯
            hc = Levels.subset _ c (Levels.cartesian-in X γ hX hγθ)
              (λ p hp → rec¬¬ (p ∈ˢ Ops.cartesian X γ)
                (λ { (x , rest) → rec¬¬ (p ∈ˢ Ops.cartesian X γ)
                  (λ { (t , hx , pair) → subst ⟨_⟩♯ (sym (Ops.cartesian-reading X γ p))
                    ∣ x , hx , ∣ t , snd (range t) ∣ x , ∣ p , hp , pair ∣¬¬ ∣¬¬ , pair ∣¬¬ ∣¬¬ })
                  rest })
                (fst col p hp))
          at : (X W : S) → ⟨ InV X ⟩♯ → ⟨ InV W ⟩♯ → ⟨ VW.WellOrder (embed X) (embed W) ⟩♯
            → ⟨ VF.CardinalLE (embed X) (embed δ) ⟩♯ → ⟨ Goal (embed X) (embed W) ⟩♯
          at X W hX hW orderᵛ small = rec¬¬ (Goal (embed X) (embed W))
            (λ { (γ , type) → rec¬¬ (Goal (embed X) (embed W))
              (λ { (c , col , range) → produce X W γ c hX (type-bound X W γ ordered type small) col range })
              (snd type) })
            (Collapses.On.hasOrderType X W ordered)
            where
            ordered : ⟨ WellOrder X W ⟩♯
            ordered = reflect-order X W orderᵛ

        closed : VRel.Closed N (embed δ)
        closed = record
          { images = Hull.images ; converses = Hull.converses ; composites = Hull.composites
          ; memberships = Hull.memberships ; collapses = collapses
          ; intersections = Hull.intersections ; restrictions = Hull.restrictions }

        base : VB.Base N (embed δ) (embed θ) (embed (subsetsOf δ)) (embed D)
        base = record
          { height = height ; closed = closed ; cover = cover ; approximation = approximation
          ; subsets = subsets ; witnesses = witnesses }
