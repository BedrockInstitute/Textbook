{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CohenCompletion {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( isSheaf; ⟨_⟩♯; Ω♯⁺≡; module Connectives )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; CodedComplete )
import Forcing.Cohen
import Forcing.RegularOpenCompletion
import Forcing.OrdinaryOperations
import Forcing.BooleanOrder
import Forcing.BinaryRelations

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open At S id using ( _⊨_ )

module FromZFC (model : OrdinaryZFC) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  private module Operations = Forcing.OrdinaryOperations.FromZFC 𝒮 model sheafS using ( extensional; hasPair; hasPower; hasSeparation; hasUnion )
  private module Conditions = Forcing.Cohen.FromZFC 𝒮 model sheafS nr using ( module OnCardinal )
  private module Completions = Forcing.RegularOpenCompletion.FromZFC 𝒮 model sheafS using ( module AtOrder )
  private module Orders = Forcing.BooleanOrder.WithOperations 𝒮 (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model) Operations.hasPair Operations.hasSeparation Operations.hasUnion Operations.hasPower using ( entry-reading; relation; module AtLattice )
  private module Relations = Forcing.BinaryRelations.WithOperations 𝒮 (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model) Operations.hasPair Operations.hasSeparation Operations.hasUnion Operations.hasPower using ( module FromFormula )

  module OnCardinal (κ : S) where

    module Cohen = Conditions.OnCardinal κ using ( base; base-positive; carrier; order; positive; relation )
    module Completion = Completions.AtOrder Cohen.carrier Cohen.relation Cohen.carrier Cohen.order using ( Nonzero; graphFormula; principal; principal-nonzero; principal-only; principal-total; module Algebra; module WithClassical )
    module Algebra = Completion.Algebra using ( bottom-empty; complement; complete; completion; lattice; positives-reading; top; bottom )

    B : S
    B = Algebra.completion

    lattice : Lattice B
    lattice = Algebra.lattice

    complement : Complement B lattice
    complement = Algebra.complement

    complete : CodedComplete B lattice
    complete = Algebra.complete

    R : S
    R = Orders.relation B

    module BooleanConditions = Orders.AtLattice B lattice Operations.extensional using ( order )
    private module Map = Relations.FromFormula Cohen.carrier B Completion.graphFormula using ( entry-reading; relation )

    principal-graph : S
    principal-graph = Map.relation

    map-reading : (p v : S) → Entry p v principal-graph
      ≡ ((p ∈ˢ Cohen.carrier) ∧̃ (v ≈ˢ fst (Completion.principal p)))
    map-reading p v = Map.entry-reading p v ∙ Ω♯⁺≡
      (λ { (hp , hv , graph) → hp , OrdinaryZFC.equality-realizes model v
        (fst (Completion.principal p)) (Completion.principal-only p v graph) })
      (λ { (hp , equal) → hp ,
        subst (λ X → ⟨ X ∈ˢ B ⟩♯) (sym (OrdinaryZFC.equality-reflects model v
          (fst (Completion.principal p)) equal)) (snd (Completion.principal p)) ,
        subst (λ X → ⟨ (p ∷ X ∷ []) ⊨ Completion.graphFormula ⟩♯)
          (sym (OrdinaryZFC.equality-reflects model v (fst (Completion.principal p)) equal))
          (Completion.principal-total p) })

    map-total : (p : S) → ⟨ p ∈ˢ Cohen.carrier ⟩♯ → ⟨ Entry p (fst (Completion.principal p)) principal-graph ⟩♯
    map-total p hp = subst ⟨_⟩♯ (sym (map-reading p (fst (Completion.principal p))))
      (hp , OrdinaryZFC.equality-realizes model (fst (Completion.principal p))
        (fst (Completion.principal p)) refl)

    map-nonzero : (p : S) → ⟨ p ∈ˢ Cohen.carrier ⟩♯ → ⟨ Completion.Nonzero (Completion.principal p) ⟩♯
    map-nonzero p hp = Completion.principal-nonzero p (Cohen.positive p hp)

    nontrivial : ⟨ Completion.Nonzero Algebra.top ⟩♯
    nontrivial same = Algebra.bottom-empty Cohen.base
      (subst (λ u → ⟨ Cohen.base ∈ˢ fst u ⟩♯) same
        (subst ⟨_⟩♯ (sym (Algebra.positives-reading Cohen.base)) Cohen.base-positive))
