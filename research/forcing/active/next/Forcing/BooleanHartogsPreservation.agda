{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure; stableTruth )

module Forcing.BooleanHartogsPreservation {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; var; _∧̇_; ¬̇_; ∀̇∈ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.OrdinalSyntax 𝒮 using ( ordinalAt )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE; cardinalLEAt )
open import Forcing.HartogsSyntax 𝒮 using ( Hartogs; hartogsAt )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
open import Forcing.ChainCondition 𝒮 using ( CountableChainCondition )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Lattice; Complement; CodedComplete )
open import Forcing.OrdinalCriteria 𝒮 using ( PredecessorBounds; predecessorBoundsAt; hartogsCriterionAt )
import Forcing.OrdinaryOperations
import Forcing.OrdinaryInduction
import Forcing.CheckBounded
import Forcing.UltrafilterConsequence
import Forcing.OrdinalCriteria
import Forcing.BooleanCheckCardinality
import Forcing.BooleanCheckOrdinals
import Forcing.BooleanHartogsBounds
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_ )

open ZFStructure 𝒮 using ( S; _∈ˢ_ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasCollection; hasPair; hasPower; hasSeparation; hasUnion )
  private module Induction = Forcing.OrdinaryInduction.FromZFC 𝒮 model describes using ( membership-induction )
  private module Quantifiers = Forcing.CheckBounded.WithOperations 𝒮 equality-reflects equality-realizes Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower Induction.membership-induction Sets.hasCollection describes using ( module AtOrder )
  private module GroundCriteria = Forcing.OrdinalCriteria.FromZFC 𝒮 model describes using ( hartogs-to-bounds )
  private module Cardinals = Forcing.BooleanCheckCardinality.FromZFC 𝒮 model describes using ( module AtAlgebra; module Checks )
  module Checks = Cardinals.Checks using ( check; check-name )

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L)
    (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))) where

    private
      z : S
      z = fst (Lattice.⊥ᴮ L)

    private module CardinalAlgebra = Cardinals.AtAlgebra B L Cm Kc R reading using ( module Order; module WithBase )
    module Order = CardinalAlgebra.Order using ( order )

    module WithBase (b : S) (hb : ⟨ b ∈ˢ B ⟩♯) where

      module WithConstants {κ} (K : Type κ) (ν : K → Σ[ t ∶ S ] ⟨ Name B t ⟩♯) where

        private module Card = CardinalAlgebra.WithBase.WithConstants b hb K ν using ( Named; check-cardinality; module Compiled )
        private module Ord = Forcing.BooleanCheckOrdinals.FromZFC.AtAlgebra.WithBase.WithConstants 𝒮 model describes B L Cm Kc R reading b hb K ν using ( check-ordinal; module Compiled )
        private module Exclusions = Forcing.BooleanHartogsBounds.FromZFC.AtAlgebra.WithBase.WithConstants 𝒮 model describes B L Cm Kc R reading b hb K ν using ( first-hartogs-exclusion; second-hartogs-exclusion; module Compiled )
        private module Transfer = Forcing.UltrafilterConsequence.FromZFC.AtAlgebra.WithConstants 𝒮 model describes B L Cm Kc R reading K ν using ( Consequence; forcing-on-names )
        private module Quantified = Quantifiers.AtOrder.WithConstants B R z Order.order K (λ c → fst (ν c)) (λ c → snd (ν c)) using ( module AtTerm )
        module Compiled = Card.Compiled using ( Forces )
        open Compiled using ( Forces )
        open Card using ( Named )

        private
          opaque
            predecessor-body : ∀ {n} → Fin n → Formula K (suc n)
            predecessor-body D = cardinalLEAt zero (suc D)

            predecessor-body-reading : ∀ {n} (D : Fin n)
              → predecessor-body D ≡ cardinalLEAt zero (suc D)
            predecessor-body-reading D = refl

          cardinal-formula : ∀ {n} (A D : Fin n) (γ : Vec S n) → Named γ → (X Y p : S)
            → ⟨ CardinalLE X Y ⟩♯ → lookup A γ ≡ Checks.check b X
            → lookup D γ ≡ Checks.check b Y → ⟨ Below B R z p b ⟩♯
            → (φ : Formula K n) → φ ≡ cardinalLEAt A D → ⟨ Forces φ γ p ⟩♯
          cardinal-formula A D γ named X Y p bound atA atD below φ same = subst
            {x = Forces (cardinalLEAt A D) γ p} {y = Forces φ γ p} ⟨_⟩♯
            (cong (λ ψ → Forces ψ γ p) (sym same))
            (Card.check-cardinality A D γ named X Y p bound atA atD below)

          named-cons : ∀ {n} (γ : Vec S n) → Named γ → (x : S) → ⟨ Name B x ⟩♯ → Named (x ∷ γ)
          named-cons γ named x hx zero = hx
          named-cons γ named x hx (suc i) = named i

          from-ordinal : ∀ {n} (φ : Formula K n) (γ : Vec S n) (p : S)
            → ⟨ Ord.Compiled.Forces φ γ p ⟩♯ → ⟨ Forces φ γ p ⟩♯
          from-ordinal φ γ p = id

          from-exclusion : ∀ {n} (φ : Formula K n) (γ : Vec S n) (p : S)
            → ⟨ Exclusions.Compiled.Forces φ γ p ⟩♯ → ⟨ Forces φ γ p ⟩♯
          from-exclusion φ γ p = id

          opaque
           unfolding Forces
           conjunction : ∀ {n} (φ ψ : Formula K n) (γ : Vec S n) (p : S)
             → ⟨ Forces φ γ p ⟩♯ → ⟨ Forces ψ γ p ⟩♯ → ⟨ Forces (φ ∧̇ ψ) γ p ⟩♯
           conjunction φ ψ γ p left right = left , right

          consequence : ∀ {n} (φ ψ : Formula K n) → Transfer.Consequence φ ψ
            → (γ : Vec S n) → Named γ → (p : S) → ⟨ Positive B z p ⟩♯
            → ⟨ Forces φ γ p ⟩♯ → ⟨ Forces ψ γ p ⟩♯
          consequence φ ψ law γ named p positive = Transfer.forcing-on-names φ ψ law γ named p positive

          criterion-consequence : ∀ {n} (A D : Fin n)
            → Transfer.Consequence (hartogsCriterionAt A D) (hartogsAt A D)
          criterion-consequence A D 𝒯 target sheafT ι η criterion =
            Forcing.OrdinalCriteria.FromZFC.hartogs-from-bounds 𝒯 target sheafT (lookup A η) (lookup D η)
              (fst criterion) (fst (snd criterion)) (snd (snd criterion))

          universal-checks : ∀ {n} (A : Fin n) (γ : Vec S n) → Named γ → (H : S)
            → lookup A γ ≡ Checks.check b H → (φ : Formula K (suc n)) (p : S)
            → ⟨ Positive B z p ⟩♯
            → ((x : S) → ⟨ x ∈ˢ H ⟩♯ → ⟨ Forces φ (Checks.check b x ∷ γ) p ⟩♯)
            → ⟨ Forces (∀̇∈ (var A) φ) γ p ⟩♯
          universal-checks A γ named H atH φ p positive all =
            Quantified.AtTerm.universal-in γ named (var A) b H hb atH φ p positive all

          universal-formula : ∀ {n} (A : Fin n) (γ : Vec S n) → Named γ → (H : S)
            → lookup A γ ≡ Checks.check b H → (φ : Formula K (suc n)) (ψ : Formula K n)
            → ψ ≡ ∀̇∈ (var A) φ → (p : S) → ⟨ Positive B z p ⟩♯
            → ((x : S) → ⟨ x ∈ˢ H ⟩♯ → ⟨ Forces φ (Checks.check b x ∷ γ) p ⟩♯)
            → ⟨ Forces ψ γ p ⟩♯
          universal-formula A γ named H atH φ ψ same p positive all = subst
            {x = Forces (∀̇∈ (var A) φ) γ p} {y = Forces ψ γ p} ⟨_⟩♯
            (cong (λ χ → Forces χ γ p) (sym same))
            (universal-checks A γ named H atH φ p positive all)

          conjunction-formula : ∀ {n} (χ φ ψ : Formula K n) → χ ≡ (φ ∧̇ ψ)
            → (γ : Vec S n) (p : S) → ⟨ Forces φ γ p ⟩♯ → ⟨ Forces ψ γ p ⟩♯ → ⟨ Forces χ γ p ⟩♯
          conjunction-formula χ φ ψ same γ p left right = subst
            {x = Forces (φ ∧̇ ψ) γ p} {y = Forces χ γ p} ⟨_⟩♯
            (cong (λ θ → Forces θ γ p) (sym same)) (conjunction φ ψ γ p left right)

        abstract
          check-predecessors : ∀ {n} (A D : Fin n) (γ : Vec S n) → Named γ → (H X p : S)
            → ⟨ PredecessorBounds H X ⟩♯ → lookup A γ ≡ Checks.check b H
            → lookup D γ ≡ Checks.check b X → ⟨ Below B R z p b ⟩♯
            → ⟨ Forces (predecessorBoundsAt A D) γ p ⟩♯
          check-predecessors A D γ named H X p bounds atH atX below =
            universal-formula A γ named H atH (predecessor-body D) (predecessorBoundsAt A D)
              (cong (∀̇∈ (var A)) (sym (predecessor-body-reading D))) p
              (fst below , fst (snd below))
              (λ x hx → cardinal-formula zero (suc D) (Checks.check b x ∷ γ)
                (named-cons γ named (Checks.check b x) (Checks.check-name B b x hb))
                x X p (bounds x hx) refl atX below (predecessor-body D) (predecessor-body-reading D))

          preserve-hartogs : ∀ {n} (A D : Fin n) (γ : Vec S n) → Named γ → (H X p : S)
            → ⟨ Hartogs H X ⟩♯ → lookup A γ ≡ Checks.check b H
            → lookup D γ ≡ Checks.check b X → ⟨ Below B R z p b ⟩♯
            → ⟨ Forces (¬̇ cardinalLEAt A D) γ p ⟩♯ → ⟨ Forces (hartogsAt A D) γ p ⟩♯
          preserve-hartogs A D γ named H X p hartogs atH atX below absent =
            consequence (hartogsCriterionAt A D) (hartogsAt A D) (criterion-consequence A D)
              γ named p (fst below , fst (snd below))
              (conjunction-formula (hartogsCriterionAt A D) (ordinalAt A) (predecessorBoundsAt A D ∧̇ (¬̇ cardinalLEAt A D)) refl γ p
                (from-ordinal (ordinalAt A) γ p (Ord.check-ordinal A γ named H p (fst hartogs) atH below))
                (conjunction (predecessorBoundsAt A D) (¬̇ cardinalLEAt A D) γ p
                  (check-predecessors A D γ named H X p (fst (GroundCriteria.hartogs-to-bounds H X hartogs)) atH atX below)
                  absent))

          first-hartogs : ∀ {n} (A D : Fin n) (γ : Vec S n) → Named γ → (ω H p : S)
            → ⟨ NaturalNumbers ω ⟩♯ → ⟨ Hartogs H ω ⟩♯
            → lookup A γ ≡ Checks.check b H → lookup D γ ≡ Checks.check b ω
            → ⟨ Below B R z p b ⟩♯ → ⟨ CountableChainCondition ω B R z ⟩♯
            → ⟨ Forces (hartogsAt A D) γ p ⟩♯
          first-hartogs A D γ named ω H p natural hartogs atH atW below chain =
            preserve-hartogs A D γ named H ω p hartogs atH atW below
              (from-exclusion (¬̇ cardinalLEAt A D) γ p
                (Exclusions.first-hartogs-exclusion A D γ named ω H p natural hartogs atH atW below chain))

          second-hartogs : ∀ {n} (A D : Fin n) (γ : Vec S n) → Named γ → (ω H J p : S)
            → ⟨ NaturalNumbers ω ⟩♯ → ⟨ Hartogs H ω ⟩♯ → ⟨ Hartogs J H ⟩♯
            → lookup A γ ≡ Checks.check b J → lookup D γ ≡ Checks.check b H
            → ⟨ Below B R z p b ⟩♯ → ⟨ CountableChainCondition ω B R z ⟩♯
            → ⟨ Forces (hartogsAt A D) γ p ⟩♯
          second-hartogs A D γ named ω H J p natural first second atJ atH below chain =
            preserve-hartogs A D γ named J H p second atJ atH below
              (from-exclusion (¬̇ cardinalLEAt A D) γ p
                (Exclusions.second-hartogs-exclusion A D γ named ω H J p natural first second atJ atH below chain))
