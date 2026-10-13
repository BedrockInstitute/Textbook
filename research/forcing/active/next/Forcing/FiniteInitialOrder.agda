{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.FiniteInitialOrder {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; binary; binary-reading )
open import Forcing.FunctionSyntax 𝒮 using ( Injection; CardinalLE )
open import Forcing.FiniteSets 𝒮 using ( Finite )
open import Forcing.WellOrder 𝒮 using ( WellOrder )
open import Forcing.OrderTypeSyntax 𝒮 using ( Collapse )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
open import Forcing.SurjectionBounds 𝒮 using ( inverseFormula; inverse-formula-reading )
import Forcing.AxiomSyntax
import Forcing.SetFunctions
import Forcing.OrdinaryFinite
import Forcing.OmegaCardinal
import Forcing.Fibers
import Forcing.WellOrderCollapse
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

private
  entrySchema : Formula S 3
  entrySchema = entryAt zero (suc zero) (suc (suc zero))

  entryFormula : S → Formula S 2
  entryFormula F = binary entrySchema (F ∷ [])

  entry-reading : (F x t : S) → ((x ∷ t ∷ []) ⊨ entryFormula F) ≡ Entry x t F
  entry-reading F x t = binary-reading entrySchema (F ∷ []) x t

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models describes using ( module Defined )
  private module FiniteSets = Forcing.OrdinaryFinite.FromTheory 𝒮 reflect realize models describes using ( module OnNaturals )
  private module Naturals = Forcing.OmegaCardinal.FromTheory 𝒮 reflect realize models describes using ( module OnNaturals )
  private module Fibers = Forcing.Fibers.FromTheory 𝒮 reflect realize models describes using ( module Family )
  private module Collapses = Forcing.WellOrderCollapse.FromTheory 𝒮 reflect realize models describes using ( module On )

  predecessors : S → S → S → S
  predecessors D W = Fibers.Family.fiber D D (inverseFormula W)

  predecessor-reading : (D W x y : S)
    → (y ∈ˢ predecessors D W x) ≡ ((y ∈ˢ D) ∧̃ Entry y x W)
  predecessor-reading D W x y = Fibers.Family.fiber-reading D D (inverseFormula W) x y
    ∙ cong ((y ∈ˢ D) ∧̃_) (inverse-formula-reading W x y)

  module OnNaturals (ω : S) (natural : ⟨ NaturalNumbers ω ⟩♯) where

    private module Finite = FiniteSets.OnNaturals ω natural using ( finite-bound )
    private module Omega = Naturals.OnNaturals ω natural using ( finite-ordinal-member )

    module OnOrder (D W : S) (order : ⟨ WellOrder D W ⟩♯)
      (finitePredecessors : (x : S) → ⟨ x ∈ˢ D ⟩♯ → ⟨ Finite ω (predecessors D W x) ⟩♯) where

      private module Order = Collapses.On D W order using ( graph-from-collapse; hasOrderType; module FromGraph )

      module AtCollapse (F : S) (collapsed : ⟨ Collapse D W F ⟩♯) where

        private module Original = Order.FromGraph F (Order.graph-from-collapse F collapsed) (fst (snd collapsed)) using ( domain; functional; injective; member-out; value-ordinal )

        module AtValue (x t : S) (root : ⟨ Entry x t F ⟩♯) where

          private
            P = predecessors D W x
          private module Inverse = Functions.Defined t P (inverseFormula F) using ( entry-reading; function; graph )

          private
            total : (z : S) → ⟨ z ∈ˢ t ⟩♯
              → ⟨ ∃̄[ y ∶ S ] (y ∈ˢ P) ∧̃ ((z ∷ y ∷ []) ⊨ inverseFormula F) ⟩♯
            total z hz = map¬¬ (λ { (y , hy , before , entry) → y ,
              subst ⟨_⟩♯ (sym (predecessor-reading D W x y)) (hy , before) ,
              subst ⟨_⟩♯ (sym (inverse-formula-reading F z y)) entry }) (Original.member-out x t z root hz)

            unique : (z y v : S) → ⟨ z ∈ˢ t ⟩♯ → ⟨ (z ∷ y ∷ []) ⊨ inverseFormula F ⟩♯
              → ⟨ (z ∷ v ∷ []) ⊨ inverseFormula F ⟩♯ → ⟨ y ≈ˢ v ⟩♯
            unique z y v hz hy hv = realize y v (Original.injective y v z z
              (subst ⟨_⟩♯ (inverse-formula-reading F z y) hy)
              (subst ⟨_⟩♯ (inverse-formula-reading F z v) hv) refl)

            inverse-injection : ⟨ Injection t P Inverse.graph ⟩♯
            inverse-injection = Inverse.function total unique , λ z v y (hz , hv) → realize z v
              (Original.functional y z v
                (subst ⟨_⟩♯ (inverse-formula-reading F z y)
                  (snd (snd (subst ⟨_⟩♯ (Inverse.entry-reading z y) hz))))
                (subst ⟨_⟩♯ (inverse-formula-reading F v y)
                  (snd (snd (subst ⟨_⟩♯ (Inverse.entry-reading v y) hv)))))

          finite : ⟨ Finite ω t ⟩♯
          finite = Finite.finite-bound t P ∣ Inverse.graph , inverse-injection ∣¬¬
            (finitePredecessors x (Original.domain x t root))

          natural-member : ⟨ t ∈ˢ ω ⟩♯
          natural-member = Omega.finite-ordinal-member t
            (Original.value-ordinal x (Original.domain x t root) t root) finite

        private module Built = Functions.Defined D ω (entryFormula F) using ( entry-reading; function; graph )

        graph : S
        graph = Built.graph

        graph-injection : ⟨ Injection D ω graph ⟩♯
        graph-injection = Built.function
          (λ x hx → map¬¬ (λ { (t , root) → t , AtValue.natural-member x t root ,
            subst ⟨_⟩♯ (sym (entry-reading F x t)) root }) (fst (snd collapsed) x hx))
          (λ x t u hx ht hu → realize t u (Original.functional x t u
            (subst ⟨_⟩♯ (entry-reading F x t) ht) (subst ⟨_⟩♯ (entry-reading F x u) hu))) ,
          λ x y t (hx , hy) → realize x y (Original.injective x y t t
            (subst ⟨_⟩♯ (entry-reading F x t) (snd (snd (subst ⟨_⟩♯ (Built.entry-reading x t) hx))))
            (subst ⟨_⟩♯ (entry-reading F y t) (snd (snd (subst ⟨_⟩♯ (Built.entry-reading y t) hy)))) refl)

      bound : ⟨ CardinalLE D ω ⟩♯
      bound = rec¬¬ (CardinalLE D ω)
        (λ { (A , ordinal , type) → map¬¬ (λ { (F , collapsed , range) →
          AtCollapse.graph F collapsed , AtCollapse.graph-injection F collapsed }) type }) Order.hasOrderType

    finite-initial-order-bound : (D W : S) → ⟨ WellOrder D W ⟩♯
      → ((x : S) → ⟨ x ∈ˢ D ⟩♯ → ⟨ Finite ω (predecessors D W x) ⟩♯)
      → ⟨ CardinalLE D ω ⟩♯
    finite-initial-order-bound D W order finitePredecessors = OnOrder.bound D W order finitePredecessors

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
