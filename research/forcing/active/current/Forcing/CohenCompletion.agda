{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.CohenCompletion {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; ∃̇_ )
open import FOL.Semantics 𝒮 using ( module At )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; CodedComplete )
import Forcing.Cohen
import Forcing.RegularOpenCompletion
import Forcing.OrdinaryOperations
import Forcing.BooleanOrder
import Forcing.BinaryRelations
import Forcing.FormulaBoolean
import Forcing.FormulaBooleanClauses
import Forcing.FormulaBooleanQuantifiers
import Forcing.FormulaFullness
import Forcing.OrdinaryWellOrder
open import Cubical.Data.Empty using () renaming ( elim to ⊥₀-elim )

open hPropView 𝒮
open At S id using ( _⊨_ )

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module Operations = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional; hasCollection; hasPair; hasPower; hasSeparation; hasUnion )
  private module Conditions = Forcing.Cohen.FromZFC 𝒮 model lem using ( module OnCardinal )
  private module Completions = Forcing.RegularOpenCompletion.FromZFC 𝒮 model using ( module AtOrder )
  private module Orders = Forcing.BooleanOrder.WithOperations 𝒮 (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model) Operations.hasPair Operations.hasSeparation Operations.hasUnion Operations.hasPower using ( entry-reading; relation; module AtLattice )
  private module Relations = Forcing.BinaryRelations.WithOperations 𝒮 (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model) Operations.hasPair Operations.hasSeparation Operations.hasUnion Operations.hasPower using ( module FromFormula )
  private module Formulas = Forcing.FormulaBoolean.FromZFC 𝒮 model using ( module AtAlgebra )
  private module Clauses = Forcing.FormulaBooleanClauses.FromZFC 𝒮 model using ( module AtAlgebra )
  private module QuantifierValues = Forcing.FormulaBooleanQuantifiers.FromZFC 𝒮 model using ( module AtAlgebra )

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

    module BooleanConditions = Orders.AtLattice B lattice Operations.extensional
    module Values = Formulas.AtAlgebra lem B lattice complement complete R (Orders.entry-reading B) using ( module WithConstants )
    module Logical = Clauses.AtAlgebra lem B lattice complement complete R (Orders.entry-reading B)
    module Quantifiers = QuantifierValues.AtAlgebra lem B lattice complement complete R (Orders.entry-reading B) using ( module WithConstants )
    module Sentences = Quantifiers.WithConstants ⊥₀ ⊥₀-rec ⊥₀-elim using ( module WithCollection )
    module FormulaPools = Sentences.WithCollection Operations.hasCollection
    module Maximum where

      module WithConstants {κ} (K : Type κ) (ι : K → S) (constants : (c : K) → ⟨ Name B (ι c) ⟩) where

        private module FormulaValues = Values.WithConstants K ι constants using ( module Formulas )
        private module Supplied = Forcing.FormulaFullness.FromZFC.AtAlgebra.WithConstants 𝒮 model lem B lattice complement complete R (Orders.entry-reading B) K ι constants using ( Fullness; fullness )

        Fullness : ∀ {n} → Formula K (suc n) → Vec S n → hProp ℓ
        Fullness = Supplied.Fullness

        abstract
          fullness : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n)
            → FormulaValues.Formulas.Named γ → ⟨ Fullness φ γ ⟩
          fullness = Supplied.fullness

    module SentenceMaximum = Maximum.WithConstants ⊥₀ ⊥₀-rec ⊥₀-elim using ( Fullness; fullness )
    private module Map = Relations.FromFormula Cohen.carrier B Completion.graphFormula using ( entry-reading; relation )

    abstract
      sentence-fullness : (φ : Formula ⊥₀ 1) → ⟨ SentenceMaximum.Fullness φ [] ⟩
      sentence-fullness φ = SentenceMaximum.fullness φ [] (λ ())

    principal-graph : S
    principal-graph = Map.relation

    map-reading : (p v : S) → Entry p v principal-graph
      ≡ ((p ∈ˢ Cohen.carrier) ⊓ (v ≈ˢ fst (Completion.principal p)))
    map-reading p v = Map.entry-reading p v ∙ ⇔toPath
      (λ { (hp , hv , graph) → hp , OrdinaryZFC.equality-realizes model v
        (fst (Completion.principal p)) (Completion.principal-only p v graph) })
      (λ { (hp , equal) → hp ,
        subst (λ X → ⟨ X ∈ˢ B ⟩) (sym (OrdinaryZFC.equality-reflects model v
          (fst (Completion.principal p)) equal)) (snd (Completion.principal p)) ,
        subst (λ X → ⟨ (p ∷ X ∷ []) ⊨ Completion.graphFormula ⟩)
          (sym (OrdinaryZFC.equality-reflects model v (fst (Completion.principal p)) equal))
          (Completion.principal-total p) })

    map-total : (p : S) → ⟨ p ∈ˢ Cohen.carrier ⟩ → ⟨ Entry p (fst (Completion.principal p)) principal-graph ⟩
    map-total p hp = subst ⟨_⟩ (sym (map-reading p (fst (Completion.principal p))))
      (hp , OrdinaryZFC.equality-realizes model (fst (Completion.principal p))
        (fst (Completion.principal p)) refl)

    map-nonzero : (p : S) → ⟨ p ∈ˢ Cohen.carrier ⟩ → ⟨ Completion.Nonzero (Completion.principal p) ⟩
    map-nonzero p hp = Completion.principal-nonzero p (Cohen.positive p hp)

    nontrivial : ⟨ Completion.Nonzero Algebra.top ⟩
    nontrivial same = Algebra.bottom-empty Cohen.base
      (subst (λ u → ⟨ Cohen.base ∈ˢ fst u ⟩) same
        (subst ⟨_⟩ (sym (Algebra.positives-reading Cohen.base)) Cohen.base-positive))
