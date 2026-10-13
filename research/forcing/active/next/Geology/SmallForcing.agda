{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Geology.SmallForcing {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic )
open import Forcing.ChainCondition 𝒮 using ( CountableChainCondition )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE )
open import Forcing.HartogsSyntax 𝒮 using ( Hartogs )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinal-transitive )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import FOL.ZFModel
import Forcing.AxiomSyntax
import Forcing.OrdinaryTheory
import Forcing.HartogsSyntax
import Forcing.OrdinalSyntax
import Forcing.CardinalSyntax
import Forcing.FunctionSyntax
import Forcing.OrdinaryHartogs
import Forcing.OrdinaryCardinals
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryOrdinals
import Forcing.OrdinaryWellOrder
import Forcing.SetFunctions
import Forcing.ProductBounds
import Forcing.CCCCardinals
import Forcing.NoNewOrdinals
import Geology.Hessenberg
import Geology.GroundReflect
import Geology.Regularity
import Geology.SimultaneousCover
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

structure-path : (T : Type (ℓ-suc ℓ)) (setT : isSet T) (eq m₁ m₂ : T → T → Ω♯ (ℓ-suc ℓ))
  → ((x y : T) → m₁ x y ≡ m₂ x y)
  → _≡_ {A = ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))}
    (record { S = T ; isSetS = setT ; _≈ˢ_ = eq ; _∈ˢ_ = m₁ })
    (record { S = T ; isSetS = setT ; _≈ˢ_ = eq ; _∈ˢ_ = m₂ })
structure-path T setT eq m₁ m₂ p i = record { S = T ; isSetS = setT ; _≈ˢ_ = eq ; _∈ˢ_ = λ x y → p x y i }

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Hart = Forcing.OrdinaryHartogs.FromZFC 𝒮 model describes using ( hartogs; hartogs-law )
  private module Cards = Forcing.OrdinaryCardinals.FromZFC 𝒮 model describes using ( compose-le; order-injection )
  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model describes using ( ω; omega-natural )
  private module WellOrders = Forcing.OrdinaryWellOrder.FromZFC 𝒮 model describes using ( hasWellOrder )
  private module Functions = Forcing.SetFunctions.FromZFC 𝒮 model describes using ( inclusion )
  private module Products = Forcing.ProductBounds.FromZFC 𝒮 model describes using ( cartesian; product-bound )
  private module Squares = Geology.Hessenberg.FromZFC 𝒮 model describes using ( hessenberg )
  private module Preservations = Forcing.CCCCardinals.FromZFC 𝒮 model describes using ( module AtGeneric )
  private module Novelty = Forcing.NoNewOrdinals.FromZFC 𝒮 model describes using ( module AtGeneric )
  private module Reflections = Geology.GroundReflect.FromZFC 𝒮 model describes using ( module AtGeneric )
  open Naturals using ( ω )

  module Ground (κ₀ : S) (ordinal : ⟨ Ordinal κ₀ ⟩♯) (infinite : ⟨ ω ⊆ˢ κ₀ ⟩♯) where

    δ : S
    δ = Hart.hartogs κ₀

    D : S
    D = Hart.hartogs δ

    δ-law : ⟨ Hartogs δ κ₀ ⟩♯
    δ-law = Hart.hartogs-law κ₀

    D-law : ⟨ Hartogs D δ ⟩♯
    D-law = Hart.hartogs-law δ

    κ₀∈δ : ⟨ κ₀ ∈ˢ δ ⟩♯
    κ₀∈δ = snd (snd δ-law κ₀ ordinal) (Functions.inclusion κ₀ κ₀ (λ x hx → hx))

    δ∈D : ⟨ δ ∈ˢ D ⟩♯
    δ∈D = snd (snd D-law δ (fst δ-law)) (Functions.inclusion δ δ (λ x hx → hx))

    infiniteδ : ⟨ ω ⊆ˢ δ ⟩♯
    infiniteδ n hn = ordinal-transitive δ (fst δ-law) κ₀ κ₀∈δ n (infinite n hn)

    κ₀-square : ⟨ CardinalLE (Products.cartesian κ₀ κ₀) κ₀ ⟩♯
    κ₀-square = Squares.hessenberg κ₀ ordinal infinite

    δ-compressed : ⟨ CardinalLE (Products.cartesian δ κ₀) δ ⟩♯
    δ-compressed = Cards.compose-le _ (Products.cartesian δ δ) δ
      (Products.product-bound δ κ₀ δ δ (Functions.inclusion δ δ (λ x hx → hx))
        (Cards.order-injection κ₀ δ (fst δ-law) ∣ inr κ₀∈δ ∣¬¬))
      (Squares.hessenberg δ (fst δ-law) infiniteδ)

  module AtGeneric (B R z : S) (order : ConditionOrder B R z)
    (U : S → Ω♯ (ℓ-suc ℓ)) (generic : Generic B R z U) where

    private module Preserve = Preservations.AtGeneric B R z order U generic using ( module AtBase )
    private module NoNew = Novelty.AtGeneric B R z order U generic using ( module Extension; target-model; module AtBase )
    private module Reflection = Reflections.AtGeneric B R z order U generic using ( module AtBase; module Truth; 𝒱 )
    module V = ZFStructure Reflection.𝒱 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
    module VOrdinals = Forcing.OrdinalSyntax Reflection.𝒱 using ( Ordinal )
    module VHartogsSyntax = Forcing.HartogsSyntax Reflection.𝒱 using ( Hartogs )
    module VCardinalSyntax = Forcing.CardinalSyntax Reflection.𝒱 using ( Cardinal; SuccessorCardinal )
    module VFunctions = Forcing.FunctionSyntax Reflection.𝒱 using ( CardinalLE )
    module VSets = FOL.ZFModel Reflection.𝒱 stableTruth using ( _⊆ˢ_ )
    module VCover = Geology.SimultaneousCover Reflection.𝒱 using ( Regular )

    private
      member-bridge : (x y : V.S) → NoNew.Extension.membership x y ≡ (x V.∈ˢ y)
      member-bridge x y = refl

    bridge : _≡_ {A = ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))} NoNew.Extension.structure Reflection.𝒱
    bridge = structure-path _ (ZFStructure.isSetS NoNew.Extension.structure) (ZFStructure._≈ˢ_ NoNew.Extension.structure)
      NoNew.Extension.membership (V._∈ˢ_) member-bridge

    abstract
      Vmodel : Forcing.OrdinaryTheory.OrdinaryZFC Reflection.𝒱
      Vmodel = Reflection.Truth.WithChoice.ordinaryZFC WellOrders.hasWellOrder

    private module VHart = Forcing.OrdinaryHartogs.FromZFC Reflection.𝒱 Vmodel Reflection.Truth.describesQ using ( hartogs-cardinal; hartogs-unique; hartogs )
    private module VCards = Forcing.OrdinaryCardinals.FromZFC Reflection.𝒱 Vmodel Reflection.Truth.describesQ using ( hartogs-successor )
    private module VOrds = Forcing.OrdinaryOrdinals.FromZFC Reflection.𝒱 Vmodel Reflection.Truth.describesQ using ( member-ordinal )
    private module VNaturals = Forcing.OrdinaryNaturals.FromZFC Reflection.𝒱 Vmodel Reflection.Truth.describesQ using ( ω; omega-natural; natural-unique )
    private module VRegular = Geology.Regularity.FromZFC Reflection.𝒱 Vmodel Reflection.Truth.describesQ using ( regular )

    module AtBase (b : S) (hb : ⟨ U b ⟩♯) where

      private module Reflected = Reflection.AtBase b hb using ( module Ground; subset-transfer; image-member )
      private module Preserved = Preserve.AtBase b hb using ( preserves-hartogs )
      private module Novel = NoNew.AtBase b hb using ( no-new-ordinals )
      open Reflected.Ground using ( embed )

      no-new-ordinals : (y : V.S) → ⟨ VOrdinals.Ordinal y ⟩♯ → ⟨ ∃̄[ α ∶ S ] Ordinal α ∧̃ (embed α V.≈ˢ y) ⟩♯
      no-new-ordinals y ordinal = Novel.no-new-ordinals y
        (transport (λ i → ⟨ Forcing.OrdinalSyntax.Ordinal (sym bridge i) y ⟩♯) ordinal)

      omega : embed ω ≡ VNaturals.ω
      omega = VNaturals.natural-unique (embed ω) VNaturals.ω
        (Reflected.Ground.omega-natural (λ axiom → OrdinaryZFC.axioms model (Forcing.AxiomSyntax.zf axiom))
          (λ axiom → Forcing.OrdinaryTheory.OrdinaryZFC.axioms Vmodel (Forcing.AxiomSyntax.zf axiom))
          ω Naturals.omega-natural)
        VNaturals.omega-natural

      module Setting (κ₀ : S) (ordinal : ⟨ Ordinal κ₀ ⟩♯) (infinite : ⟨ ω ⊆ˢ κ₀ ⟩♯)
        (size : ⟨ CardinalLE B κ₀ ⟩♯) where

        open Ground κ₀ ordinal infinite public

        chain : ⟨ CountableChainCondition κ₀ B R z ⟩♯
        chain A (positive , _) = Cards.compose-le A B κ₀
          (Functions.inclusion A B (λ p hp → fst (positive p hp))) size

        δᵛ-law : ⟨ VHartogsSyntax.Hartogs (embed δ) (embed κ₀) ⟩♯
        δᵛ-law = Preserved.preserves-hartogs κ₀ δ κ₀ chain δ-law κ₀-square

        Dᵛ-law : ⟨ VHartogsSyntax.Hartogs (embed D) (embed δ) ⟩♯
        Dᵛ-law = Preserved.preserves-hartogs κ₀ D δ chain D-law δ-compressed

        infiniteᵛ : ⟨ VSets._⊆ˢ_ VNaturals.ω (embed κ₀) ⟩♯
        infiniteᵛ = subst (λ w → ⟨ VSets._⊆ˢ_ w (embed κ₀) ⟩♯) omega
          (subst ⟨_⟩♯ (sym (Reflected.subset-transfer ω κ₀)) infinite)

        regular : VCover.Regular (embed δ)
        regular = VRegular.regular (embed δ) (embed κ₀)
          (VHart.hartogs-cardinal (embed δ) (embed κ₀) δᵛ-law)
          (Reflected.image-member κ₀ δ κ₀∈δ) infiniteᵛ
          (λ β hβ → fst (snd δᵛ-law β (VOrds.member-ordinal (embed δ) β (fst δᵛ-law) hβ)) hβ)

        successor : ⟨ VCardinalSyntax.SuccessorCardinal (embed D) (embed δ) ⟩♯
        successor = subst (λ w → ⟨ VCardinalSyntax.SuccessorCardinal w (embed δ) ⟩♯)
          (VHart.hartogs-unique (VHart.hartogs (embed δ)) (embed D) (embed δ)
            (Forcing.OrdinaryHartogs.FromZFC.hartogs-law Reflection.𝒱 Vmodel Reflection.Truth.describesQ (embed δ)) Dᵛ-law)
          (VCards.hartogs-successor (embed δ) (fst δᵛ-law))
