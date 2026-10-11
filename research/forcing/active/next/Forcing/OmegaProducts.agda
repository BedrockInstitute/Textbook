{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.OmegaProducts {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( isSheaf; ⟨_⟩♯; recΩ; module Connectives )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinal-transitive )
open import Forcing.FiniteSets 𝒮 using ( Finite )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
import Forcing.AxiomSyntax
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryOrdinals
import Forcing.OrdinaryFinite
import Forcing.FiniteProducts
import Forcing.FiniteInitialOrder
import Forcing.CanonicalPairOrder
import Forcing.ProductBounds
import Forcing.SetFunctions

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models sheafS using ( inductive-successor; natural-unique; omega-natural; successor; ω )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromTheory 𝒮 reflect realize models sheafS nr using ( omega-ordinal )
  private module FiniteSets = Forcing.OrdinaryFinite.FromTheory 𝒮 reflect realize models sheafS nr using ( module OnNaturals )
  private module FiniteProducts = Forcing.FiniteProducts.FromTheory 𝒮 reflect realize models sheafS nr using ( module OnNaturals; cartesian )
  private module InitialOrders = Forcing.FiniteInitialOrder.FromTheory 𝒮 reflect realize models sheafS nr using ( predecessor-reading; predecessors; module OnNaturals )
  private module PairOrders = Forcing.CanonicalPairOrder.FromTheory 𝒮 reflect realize models sheafS using ( module OnOrdinal )
  private module Products = Forcing.ProductBounds.FromTheory 𝒮 reflect realize models sheafS using ( cartesian; cartesian-reading; product-bound )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models sheafS using ( compose; inclusion )
  open Products public using ( cartesian; cartesian-reading )

  module OnNaturals (ω : S) (natural : ⟨ NaturalNumbers ω ⟩♯) where

    private
      ordinal : ⟨ Ordinal ω ⟩♯
      ordinal = subst (λ x → ⟨ Ordinal x ⟩♯)
        (Naturals.natural-unique Naturals.ω ω Naturals.omega-natural natural) Ordinals.omega-ordinal

    private module Order = PairOrders.OnOrdinal ω ordinal using ( carrier; predecessor-square; relation; well-order )
    private module Finite = FiniteSets.OnNaturals ω natural using ( finite-subset )
    private module Squares = FiniteProducts.OnNaturals ω natural using ( finite-cartesian; finite-natural )
    private module Initial = InitialOrders.OnNaturals ω natural using ( finite-initial-order-bound )

    finite-predecessors : (p : S) → ⟨ p ∈ˢ Order.carrier ⟩♯
      → ⟨ Finite ω (InitialOrders.predecessors Order.carrier Order.relation p) ⟩♯
    finite-predecessors p hp = recΩ (Finite ω (InitialOrders.predecessors Order.carrier Order.relation p))
      (λ { (m , hm , bound) → Finite.finite-subset
        (cartesian (Naturals.successor m) (Naturals.successor m))
        (InitialOrders.predecessors Order.carrier Order.relation p)
        (λ r hr →
          let body = subst ⟨_⟩♯ (InitialOrders.predecessor-reading Order.carrier Order.relation p r) hr
          in subst ⟨_⟩♯ (sym (cartesian-reading (Naturals.successor m) (Naturals.successor m) r))
            (bound r (fst body) (snd body)))
        (Squares.finite-cartesian (Naturals.successor m) (Naturals.successor m)
          (Squares.finite-natural (Naturals.successor m) (Naturals.inductive-successor ω (fst natural) m hm))
          (Squares.finite-natural (Naturals.successor m) (Naturals.inductive-successor ω (fst natural) m hm))) })
      (Order.predecessor-square p hp)

    omega-square-bound : ⟨ CardinalLE (cartesian ω ω) ω ⟩♯
    omega-square-bound = Initial.finite-initial-order-bound Order.carrier Order.relation
      Order.well-order finite-predecessors

    finite-countable-bound : (X : S) → ⟨ Finite ω X ⟩♯ → ⟨ CardinalLE X ω ⟩♯
    finite-countable-bound X = recΩ (CardinalLE X ω)
      (λ { (n , hn , bound) → recΩ (CardinalLE X ω)
        (λ { (F , first) → recΩ (CardinalLE X ω)
          (λ { (G , second) → Functions.compose X n ω F G first second })
          (Functions.inclusion n ω (ordinal-transitive ω ordinal n hn)) }) bound })

    countable-product-bound : (X Y : S) → ⟨ CardinalLE X ω ⟩♯ → ⟨ CardinalLE Y ω ⟩♯
      → ⟨ CardinalLE (cartesian X Y) ω ⟩♯
    countable-product-bound X Y first second = recΩ (CardinalLE (cartesian X Y) ω)
      (λ { (F , product) → recΩ (CardinalLE (cartesian X Y) ω)
        (λ { (G , square) → Functions.compose (cartesian X Y) (cartesian ω ω) ω F G product square })
        omega-square-bound }) (Products.product-bound X Y ω ω first second)

module FromZFC (model : OrdinaryZFC) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) sheafS nr public
