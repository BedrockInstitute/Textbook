{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.CohenBooleanFibers {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _⇒̇_; ∀̇_; ∀̇∈ )
open import Forcing.AxiomSyntax using ( iff )
open import Forcing.Coding 𝒮 using ( entryAt )
open import Forcing.AtomicSyntax 𝒮 using ( MemForce )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.RelationFibers 𝒮 using ( relationFiberAt )
import Forcing.OrdinaryOperations
import Forcing.OrdinaryInduction
import Forcing.OrdinaryNaturals
import Forcing.PairProperties
import Forcing.BooleanEntryValues
import Forcing.CheckBounded
import Forcing.FormulaInference
import Forcing.CohenBooleanGraph

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional; hasCollection; hasPair; hasPower; hasSeparation; hasUnion )
  private module Induction = Forcing.OrdinaryInduction.FromZFC 𝒮 model lem using ( membership-induction )
  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model using ( ω )
  private module Pairing = Forcing.PairProperties.WithEquality.WithPairing 𝒮 equality-reflects equality-realizes Sets.hasPair using ( ordered-pair )
  private module Graphs = Forcing.CohenBooleanGraph.FromZFC 𝒮 model lem using ( module Checks; module OnCardinal )
  private module Quantifiers = Forcing.CheckBounded.WithOperations 𝒮 equality-reflects equality-realizes Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower Induction.membership-induction Sets.hasCollection using ( module AtOrder )
  module Checks = Graphs.Checks using ( check; check-name )

  module OnCardinal (κ : S) where

    module Graph = Graphs.OnCardinal κ using ( graph-name; graph-valid; row-membership; module Family )
    module Family = Graph.Family using ( distinct-rows; row-bounded; row-name; row-valid; module Cohen; module Density; module Weighted )
    private module Algebra = Family.Weighted.Completion.Algebra using ( complement; complete; lattice )
    open Family.Density using ( B; R; z; order; reading )
    open Family.Weighted using ( b; hb; below-top )

    module WithConstants {λℓ} (K : Type λℓ) (ν : K → Σ[ t ∶ S ] ⟨ Name B t ⟩) where

      private module Entries = Forcing.BooleanEntryValues.FromZFC.AtAlgebra.WithBase.WithConstants 𝒮 model lem B Algebra.lattice Algebra.complement Algebra.complete R reading b hb K ν using ( checked-pair-entry; module Compiled )
      private module Quantified = Quantifiers.AtOrder.WithConstants B R z order K (λ c → fst (ν c)) (λ c → snd (ν c)) using ( module AtTerm; module Compiled )
      private module Inference = Forcing.FormulaInference.AtOrder.WithConstants 𝒮 B R z order K (λ c → fst (ν c)) using ( implication-intro; module Clauses; module Compiled )
      module Compiled = Entries.Compiled using ( Forces; eq-reading; mem-reading )
      open Compiled using ( Forces )

      Named : ∀ {n} → Vec S n → Type ℓ
      Named {n} γ = (i : Fin n) → ⟨ Name B (lookup i γ) ⟩

      private
        named-cons : ∀ {n} (γ : Vec S n) → Named γ → (t : S) → ⟨ Name B t ⟩ → Named (t ∷ γ)
        named-cons γ named t ht zero = ht
        named-cons γ named t ht (suc i) = named i

        from-inference : ∀ {n} (φ : Formula K n) (γ : Vec S n) (p : S)
          → ⟨ Inference.Compiled.Forces φ γ p ⟩ → ⟨ Forces φ γ p ⟩
        from-inference φ γ p = id

        to-inference : ∀ {n} (φ : Formula K n) (γ : Vec S n) (p : S)
          → ⟨ Forces φ γ p ⟩ → ⟨ Inference.Compiled.Forces φ γ p ⟩
        to-inference φ γ p = id

        from-quantified : ∀ {n} (φ : Formula K n) (γ : Vec S n) (p : S)
          → ⟨ Quantified.Compiled.Forces φ γ p ⟩ → ⟨ Forces φ γ p ⟩
        from-quantified φ γ p = id

        to-quantified : ∀ {n} (φ : Formula K n) (γ : Vec S n) (p : S)
          → ⟨ Forces φ γ p ⟩ → ⟨ Quantified.Compiled.Forces φ γ p ⟩
        to-quantified φ γ p = id

      private
        opaque
          fiber-body : ∀ {n} → Fin n → Fin n → Fin n → Formula K (suc n)
          fiber-body I G D = iff (entryAt (suc I) zero (suc G)) (var zero ∈̇ var (suc D))

          fiber-body-reading : ∀ {n} (I G D : Fin n)
            → fiber-body I G D ≡ iff (entryAt (suc I) zero (suc G)) (var zero ∈̇ var (suc D))
          fiber-body-reading I G D = refl

        universal-checks : ∀ {n} (W : Fin n) (γ : Vec S n) → Named γ → (X : S)
          → lookup W γ ≡ Checks.check b X → (φ : Formula K (suc n)) (p : S)
          → ⟨ Positive B z p ⟩
          → ((x : S) → ⟨ x ∈ˢ X ⟩ → ⟨ Forces φ (Checks.check b x ∷ γ) p ⟩)
          → ⟨ Forces (∀̇∈ (var W) φ) γ p ⟩
        universal-checks W γ named X atX φ p positive all =
          Quantified.AtTerm.universal-in γ named (var W) b X hb atX φ p positive all

        opaque
         unfolding Forces
         conjunction-formula : ∀ {n} (χ φ ψ : Formula K n) → χ ≡ (φ ∧̇ ψ)
           → (γ : Vec S n) (p : S) → ⟨ Forces φ γ p ⟩ → ⟨ Forces ψ γ p ⟩ → ⟨ Forces χ γ p ⟩
         conjunction-formula χ φ ψ same γ p left right = subst
           {x = Forces (φ ∧̇ ψ) γ p} {y = Forces χ γ p} ⟨_⟩
           (cong (λ θ → Forces θ γ p) (sym same)) (left , right)

      abstract
        entry-member-reading : ∀ {n} (I N G D : Fin n) (γ : Vec S n) → Named γ
          → (i k p : S) → ⟨ i ∈ˢ κ ⟩ → ⟨ k ∈ˢ Naturals.ω ⟩
          → lookup I γ ≡ Checks.check b i → lookup N γ ≡ Checks.check b k
          → lookup G γ ≡ Graph.graph-name → lookup D γ ≡ Family.row-name i
          → ⟨ Positive B z p ⟩
          → Forces (entryAt I N G) γ p ≡ Forces (var N ∈̇ var D) γ p
        entry-member-reading I N G D γ named i k p hi hk atI atN atG atD positive =
          Entries.checked-pair-entry I N G γ named (Family.Cohen.coordinate i k) i k p
            (Pairing.ordered-pair i k) atI atN (below-top p positive)
          ∙ cong (MemForce B R z p (Checks.check b (Family.Cohen.coordinate i k))) atG
          ∙ Graph.row-membership i k (Family.Cohen.coordinate i k) p hi hk (Pairing.ordered-pair i k) positive
          ∙ cong₂ (MemForce B R z p) (sym atN) (sym atD)
          ∙ sym (Compiled.mem-reading (var N) (var D) γ p)

        row-inclusion : ∀ {n} (N W D : Fin n) (γ : Vec S n) → Named γ
          → (i p : S) → lookup W γ ≡ Checks.check b Naturals.ω
          → lookup D γ ≡ Family.row-name i → ⟨ Positive B z p ⟩
          → ⟨ Forces (var N ∈̇ var D) γ p ⟩ → ⟨ Forces (var N ∈̇ var W) γ p ⟩
        row-inclusion N W D γ named i p atW atD positive member = subst ⟨_⟩
          (sym (Compiled.mem-reading (var N) (var W) γ p
            ∙ cong (MemForce B R z p (lookup N γ)) atW))
          (Family.row-bounded i (lookup N γ) p (named N) positive
            (subst ⟨_⟩ (Compiled.mem-reading (var N) (var D) γ p
              ∙ cong (MemForce B R z p (lookup N γ)) atD) member))

        fiber-subset : ∀ {n} (W D : Fin n) (γ : Vec S n) → Named γ
          → (i p : S) → lookup W γ ≡ Checks.check b Naturals.ω
          → lookup D γ ≡ Family.row-name i
          → ⟨ Forces (∀̇∈ (var D) (var zero ∈̇ var (suc W))) γ p ⟩
        fiber-subset W D γ named i p atW atD = from-inference
          (∀̇∈ (var D) (var zero ∈̇ var (suc W))) γ p
          (subst ⟨_⟩ (sym (Inference.Clauses.bounded-universal-reading (var D) (var zero ∈̇ var (suc W)) γ p))
          (subst ⟨_⟩ (sym (Inference.Clauses.universal-reading
            ((var zero ∈̇ var (suc D)) ⇒̇ (var zero ∈̇ var (suc W))) γ p))
            (λ t ht → Inference.implication-intro (var zero ∈̇ var (suc D))
              (var zero ∈̇ var (suc W)) (t ∷ γ) p
              (λ q hq member → to-inference (var zero ∈̇ var (suc W)) (t ∷ γ) q
                (row-inclusion zero (suc W) (suc D) (t ∷ γ) (named-cons γ named t ht)
                  i q atW atD (fst hq , fst (snd hq))
                  (from-inference (var zero ∈̇ var (suc D)) (t ∷ γ) q member))))))

        opaque
         unfolding Forces
         entry-member : ∀ {n} (I N G D : Fin n) (γ : Vec S n) → Named γ
           → (i k p : S) → ⟨ i ∈ˢ κ ⟩ → ⟨ k ∈ˢ Naturals.ω ⟩
           → lookup I γ ≡ Checks.check b i → lookup N γ ≡ Checks.check b k
           → lookup G γ ≡ Graph.graph-name → lookup D γ ≡ Family.row-name i
           → ⟨ Forces (iff (entryAt I N G) (var N ∈̇ var D)) γ p ⟩
         entry-member I N G D γ named i k p hi hk atI atN atG atD =
           from-inference (entryAt I N G ⇒̇ (var N ∈̇ var D)) γ p
             (Inference.implication-intro (entryAt I N G) (var N ∈̇ var D) γ p
               (λ q hq entry → to-inference (var N ∈̇ var D) γ q
                 (subst ⟨_⟩ (entry-member-reading I N G D γ named i k q hi hk atI atN atG atD
                   (fst hq , fst (snd hq))) (from-inference (entryAt I N G) γ q entry)))) ,
           from-inference ((var N ∈̇ var D) ⇒̇ entryAt I N G) γ p
             (Inference.implication-intro (var N ∈̇ var D) (entryAt I N G) γ p
               (λ q hq member → to-inference (entryAt I N G) γ q
                 (subst ⟨_⟩ (sym (entry-member-reading I N G D γ named i k q hi hk atI atN atG atD
                   (fst hq , fst (snd hq)))) (from-inference (var N ∈̇ var D) γ q member))))

        entry-member-formula : ∀ {n} (I N G D : Fin n) (γ : Vec S n) → Named γ
          → (i k p : S) → ⟨ i ∈ˢ κ ⟩ → ⟨ k ∈ˢ Naturals.ω ⟩
          → lookup I γ ≡ Checks.check b i → lookup N γ ≡ Checks.check b k
          → lookup G γ ≡ Graph.graph-name → lookup D γ ≡ Family.row-name i
          → (φ : Formula K n) → φ ≡ iff (entryAt I N G) (var N ∈̇ var D)
          → ⟨ Forces φ γ p ⟩
        entry-member-formula I N G D γ named i k p hi hk atI atN atG atD φ same = subst
          {x = Forces (iff (entryAt I N G) (var N ∈̇ var D)) γ p} {y = Forces φ γ p} ⟨_⟩
          (cong (λ ψ → Forces ψ γ p) (sym same))
          (entry-member I N G D γ named i k p hi hk atI atN atG atD)

        fiber : ∀ {n} (W G I D : Fin n) (γ : Vec S n) → Named γ
          → (i p : S) → ⟨ i ∈ˢ κ ⟩
          → lookup W γ ≡ Checks.check b Naturals.ω → lookup G γ ≡ Graph.graph-name
          → lookup I γ ≡ Checks.check b i → lookup D γ ≡ Family.row-name i
          → ⟨ Positive B z p ⟩ → ⟨ Forces (relationFiberAt W G I D) γ p ⟩
        fiber W G I D γ named i p hi atW atG atI atD positive =
          conjunction-formula (relationFiberAt W G I D)
            (∀̇∈ (var D) (var zero ∈̇ var (suc W))) (∀̇∈ (var W) (fiber-body I G D))
            (cong ((∀̇∈ (var D) (var zero ∈̇ var (suc W))) ∧̇_)
              (cong (∀̇∈ (var W)) (sym (fiber-body-reading I G D)))) γ p
            (fiber-subset W D γ named i p atW atD)
            (universal-checks W γ named Naturals.ω atW (fiber-body I G D) p positive
              (λ k hk → entry-member-formula (suc I) zero (suc G) (suc D) (Checks.check b k ∷ γ)
                (named-cons γ named (Checks.check b k) (Checks.check-name B b k hb))
                i k p hi hk atI refl atG atD (fiber-body I G D) (fiber-body-reading I G D)))
