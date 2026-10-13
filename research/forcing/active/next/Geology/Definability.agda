{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Geology.Definability {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.ZFStructure using ( stableTruth )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; KPair )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinal-transitive )
open import Forcing.HartogsSyntax 𝒮 using ( Hartogs )
open import Forcing.Infinity 𝒮 using ( Successor )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import FOL.ZFModel
import Forcing.Coding
import Forcing.Infinity
import Forcing.OrdinalSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryOrdinals
import Forcing.OrdinaryCardinals
import Forcing.OrdinaryHartogs
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryWellOrder
import Forcing.WellOrderCollapse
import Forcing.OrderTypeFunctions
import Forcing.SetFunctions
import Forcing.GraphOperations
import Forcing.PairProperties
import Forcing.GroundOrdinals
import Geology.Candidate
import Geology.BoundedSets
import Forcing.GroundHierarchy
import Geology.GroundReflect
import Geology.GroundClosure
import Geology.GroundCandidate
import Geology.GroundCodes
import Geology.SmallForcing
import Geology.ClosurePoint
import Geology.Codes
import Forcing.CardinalSyntax
import Geology.GroundCoding
import FOL.Semantics
import Geology.CandidateSyntax
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

private
  uniform : (𝒯 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) → Geology.CandidateSyntax.groundFormula 𝒯 ≡ Geology.CandidateSyntax.groundFormula 𝒮
  uniform 𝒯 = refl

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasPair; hasSeparation; hasUnion )
  private module Graphs = Forcing.GraphOperations.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( union; union-reading )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromZFC 𝒮 model describes using ( member-ordinal; successor-ordinal; union-ordinal; omega-ordinal )
  private module Cards = Forcing.OrdinaryCardinals.FromZFC 𝒮 model describes using ( compose-le )
  private module Hart = Forcing.OrdinaryHartogs.FromZFC 𝒮 model describes using ( hartogs; hartogs-law )
  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model describes using ( ω; successor; successor-spec; successor-law; successor-unique )
  private module Orders = Forcing.OrdinaryWellOrder.FromZFC 𝒮 model describes using ( hasWellOrder )
  private module Collapses = Forcing.WellOrderCollapse.FromZFC 𝒮 model describes using ( module On )
  private module Types = Forcing.OrderTypeFunctions.FromZFC 𝒮 model describes using ( forward-injection; inverse-injection )
  private module Functions = Forcing.SetFunctions.FromZFC 𝒮 model describes using ( inclusion )
  private module Equality = Forcing.PairProperties.WithEquality 𝒮 equality-reflects equality-realizes using ( module WithPairing )
  private module Pairing = Equality.WithPairing Sets.hasPair using ( ordered; ordered-pair )
  open Naturals using ( ω; successor )

  below-hartogs : (X : S) → ⟨ CardinalLE X (Hart.hartogs X) ⟩♯
  below-hartogs X = rec¬¬ (CardinalLE X (Hart.hartogs X))
    (λ { (W , order) → rec¬¬ (CardinalLE X (Hart.hartogs X))
      (λ { (β , type) → Cards.compose-le X β (Hart.hartogs X) (Types.forward-injection X W β order type)
        (Functions.inclusion β (Hart.hartogs X) (ordinal-transitive (Hart.hartogs X) (fst (Hart.hartogs-law X)) β
          (snd (snd (Hart.hartogs-law X) β (fst type)) (Types.inverse-injection X W β X order (λ x hx → hx) type)))) })
      (Collapses.On.hasOrderType X W order) })
    (Orders.hasWellOrder X)

  private
    pairSet : S → S → S
    pairSet a c = ℩ (Sets.hasPair a c)

    pairSet-reading : (a c x : S) → (x ∈ˢ pairSet a c) ≡ ((x ≈ˢ a) ∨̄ (x ≈ˢ c))
    pairSet-reading a c = ℩-spec (Sets.hasPair a c)

    join : S → S → S
    join a c = Graphs.union (pairSet a c)

    join-left : (a c x : S) → ⟨ x ∈ˢ a ⟩♯ → ⟨ x ∈ˢ join a c ⟩♯
    join-left a c x hx = subst ⟨_⟩♯ (sym (Graphs.union-reading _ x))
      ∣ a , subst ⟨_⟩♯ (sym (pairSet-reading a c a)) ∣ inl (equality-realizes a a refl) ∣¬¬ , hx ∣¬¬

    join-right : (a c x : S) → ⟨ x ∈ˢ c ⟩♯ → ⟨ x ∈ˢ join a c ⟩♯
    join-right a c x hx = subst ⟨_⟩♯ (sym (Graphs.union-reading _ x))
      ∣ c , subst ⟨_⟩♯ (sym (pairSet-reading a c c)) ∣ inr (equality-realizes c c refl) ∣¬¬ , hx ∣¬¬

    join-ordinal : (a c : S) → ⟨ Ordinal a ⟩♯ → ⟨ Ordinal c ⟩♯ → ⟨ Ordinal (join a c) ⟩♯
    join-ordinal a c ordA ordC = Ordinals.union-ordinal (pairSet a c)
      (λ x hx → rec¬¬ (Ordinal x)
        (λ { (inl same) → subst (λ w → ⟨ Ordinal w ⟩♯) (sym (equality-reflects x a same)) ordA
           ; (inr same) → subst (λ w → ⟨ Ordinal w ⟩♯) (sym (equality-reflects x c same)) ordC })
        (subst ⟨_⟩♯ (pairSet-reading a c x) hx))

  κ₀ : S → S
  κ₀ B = join (Hart.hartogs B) ω

  κ₀-ordinal : (B : S) → ⟨ Ordinal (κ₀ B) ⟩♯
  κ₀-ordinal B = join-ordinal _ _ (fst (Hart.hartogs-law B)) Ordinals.omega-ordinal

  κ₀-infinite : (B : S) → ⟨ ω ⊆ˢ κ₀ B ⟩♯
  κ₀-infinite B = join-right _ _

  κ₀-size : (B : S) → ⟨ CardinalLE B (κ₀ B) ⟩♯
  κ₀-size B = Cards.compose-le B (Hart.hartogs B) (κ₀ B) (below-hartogs B) (Functions.inclusion _ _ (join-left _ _))

  private module Reflections = Geology.GroundReflect.FromZFC 𝒮 model describes using ( module AtGeneric )
  private module Smalls = Geology.SmallForcing.FromZFC 𝒮 model describes using ( module AtGeneric )
  private module Candidates = Geology.GroundCandidate.FromZFC 𝒮 model describes using ( module AtGeneric; subsetsOf )
  private module CodesN = Geology.GroundCodes.FromZFC 𝒮 model describes using ( module AtGeneric )
  private module Closures = Geology.GroundClosure.FromZFC 𝒮 model describes using ( module AtGeneric )
  private module Points = Geology.ClosurePoint.FromZFC 𝒮 model describes using ( closure-point; rank-stage; vstage-match )
  private module Hierarchy = Forcing.GroundHierarchy.FromZFC 𝒮 model describes using ( module OnOrdinal )

  private
    successor-member : (β : S) → ⟨ β ∈ˢ successor β ⟩♯
    successor-member β = subst ⟨_⟩♯ (sym (Naturals.successor-spec β β)) ∣ inr (equality-realizes β β refl) ∣¬¬

  module AtGeneric (B R z : S) (order : ConditionOrder B R z)
    (U : S → Ω♯ (ℓ-suc ℓ)) (generic : Generic B R z U) where

    private module Reflection = Reflections.AtGeneric B R z order U generic using ( module V; module VC; module AtBase; module Truth; 𝒱 )
    private module Small = Smalls.AtGeneric B R z order U generic using ( module AtBase; Vmodel )
    private module Candidate = Candidates.AtGeneric B R z order U generic using ( module AtBase )
    private module Coding = CodesN.AtGeneric B R z order U generic using ( module AtBase )
    private module Closure = Closures.AtGeneric B R z order U generic using ( module AtBase )
    open Reflection using ( module V; module VC )
    module VCand = Geology.Candidate Reflection.𝒱 using ( GroundPredicate; Candidate; BaseP; Limit; base-record; base-predicate )
    private module VOrd = Forcing.OrdinalSyntax Reflection.𝒱 using ( Ordinal; ordinal-transitive )
    private module VInf = Forcing.Infinity Reflection.𝒱 using ( Successor )
    private module VSets = Forcing.OrdinaryOperations.FromZFC Reflection.𝒱 Small.Vmodel Reflection.Truth.describesQ using ( hasFoundation )
    private module VCards = Forcing.OrdinaryCardinals.FromZFC Reflection.𝒱 Small.Vmodel Reflection.Truth.describesQ using ( successor-unique )
    private module VBounded = Geology.BoundedSets.FromZFC Reflection.𝒱 Small.Vmodel Reflection.Truth.describesQ using ( inclusion )
    private module VPairs = Forcing.PairProperties.WithEquality Reflection.𝒱 (λ x y e → e) (λ x y e → e) using ( kPair-injective )
    private module VCodes = Geology.Codes Reflection.𝒱 using ( Codes )
    private
      emptyV : ⊥₀ → V.S
      emptyV ()
    private module VSem = FOL.Semantics.At Reflection.𝒱 (stableTruth (ZFStructure.S Reflection.𝒱)) ⊥₀ emptyV using ( _⊨_ )
    open VSem public using () renaming ( _⊨_ to _⊨ⱽ_ )

    module AtBase (b : S) (hb : ⟨ U b ⟩♯) where

      private module Reflected = Reflection.AtBase b hb using ( module Ground; membership; ground-membership; image-member; kpair-transfer )
      open Reflected using ( membership; image-member )
      open Reflected.Ground public using ( embed )
      private module Images = Forcing.GroundOrdinals.WithFoundation 𝒮 Reflection.𝒱 equality-reflects (λ x y e → e) (λ x y e → e) VSets.hasFoundation embed Reflected.Ground.injective Reflected.Ground.membership-reading using ( image-ordinal )
      private module Settled = Small.AtBase b hb using ( no-new-ordinals; module Setting )
      private module Setting = Settled.Setting (κ₀ B) (κ₀-ordinal B) (κ₀-infinite B) (κ₀-size B) using ( δ; D; regular; successor; δ∈D )

      open Setting using ( δ; D )

      r₀ : S
      r₀ = Candidates.subsetsOf δ

      parameter : S
      parameter = Pairing.ordered δ r₀

      private
        same : {v w : V.S} → ⟨ v V.≈ˢ w ⟩♯ → v ≡ w
        same e = e

        member-down : (x y : S) → ⟨ embed x V.∈ˢ embed y ⟩♯ → ⟨ x ∈ˢ y ⟩♯
        member-down x y = subst ⟨_⟩♯ (Reflected.ground-membership x y)

        parameter-pair : ⟨ VC.KPair (embed parameter) (embed δ) (embed r₀) ⟩♯
        parameter-pair = subst ⟨_⟩♯ (sym (Reflected.kpair-transfer parameter δ r₀)) (Pairing.ordered-pair δ r₀)

        successor-up : (β : S) → ⟨ VInf.Successor (embed β) (embed (successor β)) ⟩♯
        successor-up β y′ =
          (λ hy → rec¬¬ ((y′ V.∈ˢ embed β) ∨̄ (y′ V.≈ˢ embed β))
            (λ { (y , hy₀ , e) → subst (λ w → ⟨ (w V.∈ˢ embed β) ∨̄ (w V.≈ˢ embed β) ⟩♯) (same e)
              (map¬¬ (λ { (inl below) → inl (image-member y β below) ; (inr eq) → inr (cong embed (equality-reflects y β eq)) })
                (subst ⟨_⟩♯ (Naturals.successor-spec β y) hy₀)) })
            (membership (successor β) y′ hy)) ,
          rec¬¬ (y′ V.∈ˢ embed (successor β))
            (λ { (inl below) → rec¬¬ (y′ V.∈ˢ embed (successor β))
                   (λ { (y , hy , e) → subst (λ w → ⟨ w V.∈ˢ embed (successor β) ⟩♯) (same e)
                     (image-member y (successor β) (subst ⟨_⟩♯ (sym (Naturals.successor-spec β y)) ∣ inl hy ∣¬¬)) })
                   (membership β y′ below)
               ; (inr eq) → subst (λ w → ⟨ w V.∈ˢ embed (successor β) ⟩♯) (sym (same eq)) (image-member β (successor β) (successor-member β)) })

        successor-down : (β s : S) → ⟨ VInf.Successor (embed β) (embed s) ⟩♯ → ⟨ Successor β s ⟩♯
        successor-down β s law y =
          (λ hy → map¬¬ (λ { (inl below) → inl (member-down y β below) ; (inr eq) → inr (equality-realizes y β (Reflected.Ground.injective y β (same eq))) })
            (fst (law (embed y)) (image-member y s hy))) ,
          (λ which → member-down y s (snd (law (embed y)) (map¬¬ (λ { (inl below) → inl (image-member y β below) ; (inr eq) → inr (cong embed (equality-reflects y β eq)) }) which)))

      module AtHeight (θ : S) (ordinal : ⟨ Ordinal θ ⟩♯) (limit : (β : S) → ⟨ β ∈ˢ θ ⟩♯ → ⟨ successor β ∈ˢ θ ⟩♯)
        (Dθ : ⟨ D ∈ˢ θ ⟩♯) (F : S) (stages : ⟨ Hierarchy.OnOrdinal.Stages θ ordinal F ⟩♯) where

        private module Hull = Closure.AtBase.AtHierarchy b hb θ ordinal F stages limit using ( N; in-N; from-N )
        private module Base = Candidate.AtBase.AtSetting b hb (κ₀ B) (κ₀-ordinal B) (κ₀-infinite B) (κ₀-size B) θ ordinal F stages limit Dθ using ( base )
        open Hull public using ( N )
        open Hull using ( in-N; from-N )

        ordinalᵛ : ⟨ VOrd.Ordinal (embed θ) ⟩♯
        ordinalᵛ = Images.image-ordinal θ ordinal

        private module Codes′ = Coding.AtBase.AtHierarchy b hb θ ordinal F stages limit ordinalᵛ using ( decodes; module WithClosure )

        limitᵛ : ⟨ VCand.Limit (embed θ) ⟩♯
        limitᵛ β′ hβ′ = rec¬¬ (Goal β′)
          (λ { (β , hβ , e) → subst (λ w → ⟨ Goal w ⟩♯) (same e)
            ∣ embed (successor β) , image-member (successor β) θ (limit β hβ) , successor-up β ∣¬¬ })
          (membership θ β′ hβ′)
          where
          Goal : V.S → Ω♯ (ℓ-suc ℓ)
          Goal w = ∃̄[ s ∶ V.S ] (s V.∈ˢ embed θ) ∧̃ VInf.Successor w s

        Dθᵛ : ⟨ embed D V.∈ˢ embed θ ⟩♯
        Dθᵛ = image-member D θ Dθ

        N-candidate : (closure : ⟨ Geology.GroundCoding.CodingClosed 𝒮 θ F ⟩♯)
          → ⟨ VCand.Candidate N (embed θ) (embed δ) (embed r₀) (embed D) ⟩♯
        N-candidate closure = ordinalᵛ , limitᵛ , Setting.successor , Dθᵛ ,
          VCand.base-predicate N (embed δ) (embed θ) (embed r₀) (embed D) Base.base ,
          Codes′.WithClosure.coded closure

        N-includes : (M : V.S) → ⟨ VCand.BaseP M (embed δ) (embed θ) (embed r₀) (embed D) ⟩♯
          → ⟨ Geology.BoundedSets.Coded Reflection.𝒱 VCodes.Codes M (embed θ) ⟩♯
          → (x : V.S) → ⟨ x V.∈ˢ M ⟩♯ → ⟨ ∃̄[ a ∶ S ] (embed a V.≈ˢ x) ⟩♯
        N-includes M baseM codedM x hx = map¬¬ (λ { (y , _ , e) → y , e })
          (from-N x (VBounded.inclusion VCodes.Codes M N (embed δ) (embed θ) (embed r₀) (embed D) ordinalᵛ
            (VOrd.ordinal-transitive (embed θ) ordinalᵛ (embed D) Dθᵛ) Setting.successor Setting.regular
            (VCand.base-record M (embed δ) (embed θ) (embed r₀) (embed D) baseM) Base.base codedM Codes′.decodes x hx))

        N-member : (a : S) → ⟨ Hierarchy.OnOrdinal.AtLimit.InV θ ordinal F stages limit a ⟩♯ → ⟨ embed a V.∈ˢ N ⟩♯
        N-member = in-N

      private
        ordinalD : ⟨ Ordinal D ⟩♯
        ordinalD = fst (Hart.hartogs-law δ)

      forward : (a : S) → ⟨ VCand.GroundPredicate (embed a) (embed parameter) ⟩♯
      forward a = rec¬¬ Goal at-rank (Points.rank-stage a)
        where
        Goal : Ω♯ (ℓ-suc ℓ)
        Goal = VCand.GroundPredicate (embed a) (embed parameter)
        at-height : (ρ v θ : S) → ⟨ Ordinal θ ⟩♯ → ⟨ Geology.ClosurePoint.VStage 𝒮 ρ v ⟩♯ → ⟨ a ⊆ˢ v ⟩♯
          → ⟨ ρ ∈ˢ θ ⟩♯ → ⟨ D ∈ˢ θ ⟩♯ → ((β : S) → ⟨ β ∈ˢ θ ⟩♯ → ⟨ successor β ∈ˢ θ ⟩♯)
          → ((F : S) → ⟨ Geology.ClosurePoint.Stages 𝒮 θ F ⟩♯ → ⟨ Geology.GroundCoding.CodingClosed 𝒮 θ F ⟩♯) → ⟨ Goal ⟩♯
        at-height ρ v θ ordθ hv av ρθ Dθ limit closed = rec¬¬ Goal
          (λ { (F , graph , coverage) → rec¬¬ Goal
            (λ { (s , es) → let
                module H = AtHeight θ ordθ limit Dθ F (graph , coverage)
                inside = ∣ ρ , ρθ , ∣ s , es , subst (λ w → ⟨ a ⊆ˢ w ⟩♯) (Points.vstage-match θ F ρ s v ordθ (graph , coverage) ρθ es hv) av ∣¬¬ ∣¬¬
              in ∣ embed θ , ∣ H.N , ∣ embed δ , ∣ embed r₀ , ∣ embed D , parameter-pair ,
                H.N-candidate (closed F (graph , coverage)) , H.N-member a inside ∣¬¬ ∣¬¬ ∣¬¬ ∣¬¬ ∣¬¬ })
            (coverage ρ ρθ) })
          (Hierarchy.OnOrdinal.Recursion.complete θ ordθ)
        at-stage : (ρ : S) → ⟨ Ordinal ρ ⟩♯ → (v : S) → ⟨ Geology.ClosurePoint.VStage 𝒮 ρ v ⟩♯ → ⟨ a ⊆ˢ v ⟩♯ → ⟨ Goal ⟩♯
        at-stage ρ ordρ v hv av = rec¬¬ Goal
          (λ { (θ , ordθ , θ*θ , limit , closed) → at-height ρ v θ ordθ hv av
            (ordinal-transitive θ ordθ θ* θ*θ ρ (join-right _ _ ρ (successor-member ρ)))
            (ordinal-transitive θ ordθ θ* θ*θ D (join-left _ _ D (successor-member D))) limit closed })
          (Points.closure-point θ* (join-ordinal _ _ (Ordinals.successor-ordinal D ordinalD) (Ordinals.successor-ordinal ρ ordρ)))
          where
          θ* = join (successor D) (successor ρ)
        at-rank : Σ[ ρ ∶ S ] ⟨ Ordinal ρ ∧̃ (∃̄[ v ∶ S ] Geology.ClosurePoint.VStage 𝒮 ρ v ∧̃ (a ⊆ˢ v)) ⟩♯ → ⟨ Goal ⟩♯
        at-rank (ρ , ordρ , found) = rec¬¬ Goal (λ { (v , hv , av) → at-stage ρ ordρ v hv av }) found

      reverse : (x : V.S) → ⟨ VCand.GroundPredicate x (embed parameter) ⟩♯ → ⟨ ∃̄[ a ∶ S ] (embed a V.≈ˢ x) ⟩♯
      reverse x = rec¬¬ Goal λ { (θ′ , rest) → rec¬¬ Goal (λ { (M , rest) → rec¬¬ Goal (λ { (δ′ , rest) →
        rec¬¬ Goal (λ { (r′ , rest) → rec¬¬ Goal (λ { (D′ , pair , candidate , hx) →
          at θ′ M δ′ r′ D′ pair candidate hx }) rest }) rest }) rest }) rest }
        where
        Goal : Ω♯ (ℓ-suc ℓ)
        Goal = ∃̄[ a ∶ S ] (embed a V.≈ˢ x)
        at : (θ′ M δ′ r′ D′ : V.S) → ⟨ VC.KPair (embed parameter) δ′ r′ ⟩♯
          → ⟨ VCand.Candidate M θ′ δ′ r′ D′ ⟩♯ → ⟨ x V.∈ˢ M ⟩♯ → ⟨ Goal ⟩♯
        at θ′ M δ′ r′ D′ pair (ordθ′ , limit′ , successor′ , Dθ′ , baseM , codedM) hx =
          rec¬¬ Goal (λ { (θ , ordθ , e) → with-height θ ordθ (same e) }) (Settled.no-new-ordinals θ′ ordθ′)
          where
          sides = VPairs.kPair-injective (embed parameter) (embed δ) (embed r₀) δ′ r′ parameter-pair pair
          δδ′ : embed δ ≡ δ′
          δδ′ = fst sides
          rr′ : embed r₀ ≡ r′
          rr′ = snd sides
          DD′ : embed D ≡ D′
          DD′ = VCards.successor-unique (embed D) D′ (embed δ) Setting.successor
            (subst (λ w → ⟨ Forcing.CardinalSyntax.SuccessorCardinal Reflection.𝒱 D′ w ⟩♯) (sym δδ′) successor′)
          with-height : (θ : S) → ⟨ Ordinal θ ⟩♯ → embed θ ≡ θ′ → ⟨ Goal ⟩♯
          with-height θ ordθ θθ′ = rec¬¬ Goal
            (λ { (F , graph , coverage) → H.N-includes F (graph , coverage) M baseM′ codedM′ x hx })
            (Hierarchy.OnOrdinal.Recursion.complete θ ordθ)
            where
            limit : (β : S) → ⟨ β ∈ˢ θ ⟩♯ → ⟨ successor β ∈ˢ θ ⟩♯
            limit β hβ = rec¬¬ (successor β ∈ˢ θ)
              (λ { (s′ , hs′ , law) → rec¬¬ (successor β ∈ˢ θ)
                (λ { (s , hs , es) → subst (λ w → ⟨ w ∈ˢ θ ⟩♯) (Naturals.successor-unique β s
                    (successor-down β s (subst (λ w → ⟨ VInf.Successor (embed β) w ⟩♯) (sym (same es)) law))) hs })
                (membership θ s′ (subst (λ w → ⟨ s′ V.∈ˢ w ⟩♯) (sym θθ′) hs′)) })
              (limit′ (embed β) (subst (λ w → ⟨ embed β V.∈ˢ w ⟩♯) θθ′ (image-member β θ hβ)))
            Dθ : ⟨ D ∈ˢ θ ⟩♯
            Dθ = member-down D θ (subst (λ w → ⟨ w V.∈ˢ embed θ ⟩♯) (sym DD′) (subst (λ w → ⟨ D′ V.∈ˢ w ⟩♯) (sym θθ′) Dθ′))
            module H (F : S) (stages : ⟨ Hierarchy.OnOrdinal.Stages θ ordθ F ⟩♯) = AtHeight θ ordθ limit Dθ F stages
            baseM′ : ⟨ VCand.BaseP M (embed δ) (embed θ) (embed r₀) (embed D) ⟩♯
            baseM′ = subst (λ w → ⟨ VCand.BaseP M (embed δ) (embed θ) (embed r₀) w ⟩♯) (sym DD′)
              (subst (λ w → ⟨ VCand.BaseP M (embed δ) (embed θ) w D′ ⟩♯) (sym rr′)
              (subst (λ w → ⟨ VCand.BaseP M (embed δ) w r′ D′ ⟩♯) (sym θθ′)
              (subst (λ w → ⟨ VCand.BaseP M w θ′ r′ D′ ⟩♯) (sym δδ′) baseM)))
            codedM′ : ⟨ Geology.BoundedSets.Coded Reflection.𝒱 VCodes.Codes M (embed θ) ⟩♯
            codedM′ = subst (λ w → ⟨ Geology.BoundedSets.Coded Reflection.𝒱 VCodes.Codes M w ⟩♯) (sym θθ′) codedM

      ground-definable : (x : V.S)
        → (⟨ ∃̄[ a ∶ S ] (embed a V.≈ˢ x) ⟩♯ → ⟨ VCand.GroundPredicate x (embed parameter) ⟩♯)
          × (⟨ VCand.GroundPredicate x (embed parameter) ⟩♯ → ⟨ ∃̄[ a ∶ S ] (embed a V.≈ˢ x) ⟩♯)
      ground-definable x =
        rec¬¬ (VCand.GroundPredicate x (embed parameter))
          (λ { (a , e) → subst (λ w → ⟨ VCand.GroundPredicate w (embed parameter) ⟩♯) (same e) (forward a) }) ,
        reverse x

      Ground : V.S → Ω♯ (ℓ-suc ℓ)
      Ground x = ∃̄[ a ∶ S ] (embed a V.≈ˢ x)

      formula-reading : (x : V.S) → ((x ∷ embed parameter ∷ []) ⊨ⱽ Geology.CandidateSyntax.groundFormula 𝒮)
        ≡ VCand.GroundPredicate x (embed parameter)
      formula-reading x = at _ _ parameter-path
        where
        at : (p q : V.S) → p ≡ q → ((x ∷ q ∷ []) ⊨ⱽ Geology.CandidateSyntax.groundFormula 𝒮) ≡ VCand.GroundPredicate x q
        at p q e = subst (λ w → ((x ∷ w ∷ []) ⊨ⱽ Geology.CandidateSyntax.groundFormula 𝒮) ≡ VCand.GroundPredicate x w) e
          (subst (λ φ → ((x ∷ p ∷ []) ⊨ⱽ φ) ≡ VCand.GroundPredicate x p) (uniform Reflection.𝒱)
            (Geology.CandidateSyntax.ground-reading Reflection.𝒱 emptyV x p))
        parameter-path : embed parameter ≡ embed parameter
        parameter-path = refl

      ground-definable-formula : Σ[ r ∶ S ] ((x : V.S)
        → (⟨ Ground x ⟩♯ → ⟨ (x ∷ embed r ∷ []) ⊨ⱽ Geology.CandidateSyntax.groundFormula 𝒮 ⟩♯)
          × (⟨ (x ∷ embed r ∷ []) ⊨ⱽ Geology.CandidateSyntax.groundFormula 𝒮 ⟩♯ → ⟨ Ground x ⟩♯))
      ground-definable-formula = parameter , λ x →
        (λ inside → subst ⟨_⟩♯ (sym (formula-reading x)) (fst (ground-definable x) inside)) ,
        (λ holds → snd (ground-definable x) (subst ⟨_⟩♯ (formula-reading x) holds))
