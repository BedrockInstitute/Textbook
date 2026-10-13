{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.FirstHartogsProducts {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Choice 𝒮 using ( HasChoice )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinal-transitive )
open import Forcing.HartogsSyntax 𝒮 using ( Hartogs )
import Forcing.AxiomSyntax
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryOrdinals
import Forcing.CountableBounds
import Forcing.CountableInsert
import Forcing.InitialOrderBounds
import Forcing.CanonicalPairOrder
import Forcing.ProductBounds
import Forcing.SetFunctions
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( rec¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) (choice : HasChoice) where

  private module Numbers = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models describes using ( natural-unique; omega-natural; successor; ω )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromTheory 𝒮 reflect realize models describes using ( member-ordinal; omega-ordinal )
  private module Countable = Forcing.CountableBounds.FromTheory 𝒮 reflect realize models describes choice using ( module OnNaturals )
  private module Insertion = Forcing.CountableInsert.FromTheory 𝒮 reflect realize models describes choice using ( module OnNaturals )
  private module InitialOrders = Forcing.InitialOrderBounds.FromTheory 𝒮 reflect realize models describes using ( predecessor-reading; predecessors; module OnHartogs )
  private module PairOrders = Forcing.CanonicalPairOrder.FromTheory 𝒮 reflect realize models describes using ( module OnOrdinal )
  private module Products = Forcing.ProductBounds.FromTheory 𝒮 reflect realize models describes using ( cartesian; cartesian-reading; product-bound )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models describes using ( compose; inclusion )
  open Products public using ( cartesian; cartesian-reading )

  private
    compose-bound : (A B C : S) → ⟨ CardinalLE A B ⟩♯ → ⟨ CardinalLE B C ⟩♯ → ⟨ CardinalLE A C ⟩♯
    compose-bound A B C first second = rec¬¬ (CardinalLE A C)
      (λ { (F , included) → rec¬¬ (CardinalLE A C)
        (λ { (G , bounded) → Functions.compose A B C F G included bounded }) second }) first

  module OnNaturals (ω : S) (natural : ⟨ NaturalNumbers ω ⟩♯) where

    private module Bounds = Countable.OnNaturals ω natural using ( countable-product-bound )
    private module Insertions = Insertion.OnNaturals ω natural using ( successor-bound )

    private
      omega-ordinal : ⟨ Ordinal ω ⟩♯
      omega-ordinal = subst (λ A → ⟨ Ordinal A ⟩♯)
        (Numbers.natural-unique Numbers.ω ω Numbers.omega-natural natural) Ordinals.omega-ordinal

    module OnHartogs (H : S) (hartogs : ⟨ Hartogs H ω ⟩♯) where

      private module Order = PairOrders.OnOrdinal H (fst hartogs) using ( carrier; predecessor-square; relation; well-order )
      private module Initial = InitialOrders.OnHartogs H ω hartogs using ( initial-order-bound )

      countable-predecessors : (p : S) → ⟨ p ∈ˢ Order.carrier ⟩♯
        → ⟨ CardinalLE (InitialOrders.predecessors Order.carrier Order.relation p) ω ⟩♯
      countable-predecessors p hp = rec¬¬ (CardinalLE P ω)
        (λ { (m , hm , bound) → compose-bound P (cartesian (Numbers.successor m) (Numbers.successor m)) ω
          (Functions.inclusion P (cartesian (Numbers.successor m) (Numbers.successor m))
            (λ r hr → let body = subst ⟨_⟩♯ (InitialOrders.predecessor-reading Order.carrier Order.relation p r) hr
              in subst ⟨_⟩♯ (sym (cartesian-reading (Numbers.successor m) (Numbers.successor m) r))
                (bound r (fst body) (snd body))))
          (Bounds.countable-product-bound (Numbers.successor m) (Numbers.successor m)
            (Insertions.successor-bound m (fst (snd hartogs m (Ordinals.member-ordinal H m (fst hartogs) hm)) hm))
            (Insertions.successor-bound m (fst (snd hartogs m (Ordinals.member-ordinal H m (fst hartogs) hm)) hm))) })
        (Order.predecessor-square p hp)
        where
        P = InitialOrders.predecessors Order.carrier Order.relation p

      square-bound : ⟨ CardinalLE (cartesian H H) H ⟩♯
      square-bound = Initial.initial-order-bound Order.carrier Order.relation Order.well-order countable-predecessors

      omega-member : ⟨ ω ∈ˢ H ⟩♯
      omega-member = snd (snd hartogs ω omega-ordinal) (Functions.inclusion ω ω (λ x hx → hx))

      omega-bound : ⟨ CardinalLE ω H ⟩♯
      omega-bound = Functions.inclusion ω H (ordinal-transitive H (fst hartogs) ω omega-member)

      mixed-bound : ⟨ CardinalLE (cartesian H ω) H ⟩♯
      mixed-bound = compose-bound (cartesian H ω) (cartesian H H) H
        (Products.product-bound H ω H H (Functions.inclusion H H (λ x hx → hx)) omega-bound) square-bound

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes (axioms Forcing.AxiomSyntax.choice) public
