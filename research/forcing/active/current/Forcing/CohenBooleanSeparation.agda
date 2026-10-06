{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.CohenBooleanSeparation {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; _≐_; _⇒̇_; ∀̇∈ )
open import FOL.Manipulation.Renaming using ( renameFo; liftρ )
open import Forcing.AxiomSyntax using ( iff )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.FunctionRenaming 𝒮 using ( entry-renaming )
open import Forcing.RelationFibers 𝒮 using ( relationFiberAt; rowAgreementAt; separatedRowsAt; powerInjectionAt )
import Forcing.OrdinaryOperations
import Forcing.OrdinaryInduction
import Forcing.OrdinaryNaturals
import Forcing.AtomicEquivalence
import Forcing.CheckBounded
import Forcing.FormulaInference
import Forcing.FormulaRenaming
import Forcing.BooleanFiberRules
import Forcing.CohenBooleanFibers

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional; hasCollection; hasPair; hasPower; hasSeparation; hasUnion )
  private module Induction = Forcing.OrdinaryInduction.FromZFC 𝒮 model lem using ( membership-induction )
  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model using ( ω )
  private module Equivalence = Forcing.AtomicEquivalence.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( module AtOrder )
  private module Quantifiers = Forcing.CheckBounded.WithOperations 𝒮 equality-reflects equality-realizes Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower Induction.membership-induction Sets.hasCollection using ( module AtOrder )
  private module Fibers = Forcing.CohenBooleanFibers.FromZFC 𝒮 model lem using ( module Checks; module OnCardinal )
  module Checks = Fibers.Checks using ( check; check-name )

  module OnCardinal (κ : S) where

    private module Core = Fibers.OnCardinal κ using ( module Family; module Graph; module WithConstants )
    module Family = Core.Family using ( distinct-rows; row-name; row-valid; module Density; module Weighted )
    module Graph = Core.Graph using ( graph-name; graph-valid )
    private module Algebra = Family.Weighted.Completion.Algebra using ( complement; complete; lattice )
    open Family.Density using ( B; R; z; order; reading )
    open Family.Weighted using ( b; hb )
    private module Atomic = Equivalence.AtOrder B R z order using ( reflexive )

    module WithConstants {λℓ} (K : Type λℓ) (ν : K → Σ[ t ∶ S ] ⟨ Name B t ⟩) where

      private module Rows = Core.WithConstants K ν using ( Named; fiber; module Compiled )
      private module Rules = Forcing.BooleanFiberRules.FromZFC.AtAlgebra.WithConstants 𝒮 model lem B Algebra.lattice Algebra.complement Algebra.complete R reading K ν using ( fiber-equality; separated-injection; module Compiled )
      private module Quantified = Quantifiers.AtOrder.WithConstants B R z order K (λ c → fst (ν c)) (λ c → snd (ν c)) using ( module AtTerm )
      private module Inference = Forcing.FormulaInference.AtOrder.WithConstants 𝒮 B R z order K (λ c → fst (ν c)) using ( implication-intro; module Compiled )
      private module Renaming = Forcing.FormulaRenaming.AtParameters.WithConstants 𝒮 B R z K (λ c → fst (ν c)) using ( forces-rename )
      module Compiled = Rows.Compiled using ( Forces; eq-reading )
      open Compiled using ( Forces )
      open Rows using ( Named )

      private
        opaque
          indices-body : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Formula K n
          indices-body W G I J = rowAgreementAt W G I J ⇒̇ (var I ≐ var J)

          indices-body-reading : ∀ {n} (W G I J : Fin n)
            → indices-body W G I J ≡ (rowAgreementAt W G I J ⇒̇ (var I ≐ var J))
          indices-body-reading W G I J = refl

          inner-body : ∀ {n} → Fin n → Fin n → Fin n → Formula K (suc n)
          inner-body A W G = ∀̇∈ (var (suc A))
            (indices-body (suc (suc W)) (suc (suc G)) (suc zero) zero)

          inner-body-reading : ∀ {n} (A W G : Fin n)
            → inner-body A W G ≡ ∀̇∈ (var (suc A))
              (indices-body (suc (suc W)) (suc (suc G)) (suc zero) zero)
          inner-body-reading A W G = refl

        separated-spelling : ∀ {n} (A W G : Fin n)
          → separatedRowsAt A W G ≡ ∀̇∈ (var A) (inner-body A W G)
        separated-spelling A W G = cong (∀̇∈ (var A))
          (cong (∀̇∈ (var (suc A)))
            (sym (indices-body-reading (suc (suc W)) (suc (suc G)) (suc zero) zero))
            ∙ sym (inner-body-reading A W G))

        named-cons : ∀ {n} (γ : Vec S n) → Named γ → (t : S) → ⟨ Name B t ⟩ → Named (t ∷ γ)
        named-cons γ named t ht zero = ht
        named-cons γ named t ht (suc i) = named i

        to-rules : ∀ {n} (φ : Formula K n) (γ : Vec S n) (p : S)
          → ⟨ Forces φ γ p ⟩ → ⟨ Rules.Compiled.Forces φ γ p ⟩
        to-rules φ γ p = id

        from-rules : ∀ {n} (φ : Formula K n) (γ : Vec S n) (p : S)
          → ⟨ Rules.Compiled.Forces φ γ p ⟩ → ⟨ Forces φ γ p ⟩
        from-rules φ γ p = id

        from-inference : ∀ {n} (φ : Formula K n) (γ : Vec S n) (p : S)
          → ⟨ Inference.Compiled.Forces φ γ p ⟩ → ⟨ Forces φ γ p ⟩
        from-inference φ γ p = id

        to-inference : ∀ {n} (φ : Formula K n) (γ : Vec S n) (p : S)
          → ⟨ Forces φ γ p ⟩ → ⟨ Inference.Compiled.Forces φ γ p ⟩
        to-inference φ γ p = id

        universal-checks : ∀ {n} (A : Fin n) (γ : Vec S n) → Named γ → (X : S)
          → lookup A γ ≡ Checks.check b X → (φ : Formula K (suc n)) (p : S)
          → ⟨ Positive B z p ⟩
          → ((x : S) → ⟨ x ∈ˢ X ⟩ → ⟨ Forces φ (Checks.check b x ∷ γ) p ⟩)
          → ⟨ Forces (∀̇∈ (var A) φ) γ p ⟩
        universal-checks A γ named X atX φ p positive all =
          Quantified.AtTerm.universal-in γ named (var A) b X hb atX φ p positive all

        universal-formula : ∀ {n} (A : Fin n) (γ : Vec S n) → Named γ → (X : S)
          → lookup A γ ≡ Checks.check b X → (φ : Formula K (suc n)) (ψ : Formula K n)
          → ψ ≡ ∀̇∈ (var A) φ → (p : S) → ⟨ Positive B z p ⟩
          → ((x : S) → ⟨ x ∈ˢ X ⟩ → ⟨ Forces φ (Checks.check b x ∷ γ) p ⟩)
          → ⟨ Forces ψ γ p ⟩
        universal-formula A γ named X atX φ ψ same p positive all = subst
          {x = Forces (∀̇∈ (var A) φ) γ p} {y = Forces ψ γ p} ⟨_⟩
          (cong (λ χ → Forces χ γ p) (sym same))
          (universal-checks A γ named X atX φ p positive all)

        equality-or-contradiction : (i j : S)
          → ((⟨ i ≈ˢ j ⟩ → ⊥₀) → ⟨ ⊥ {ℓ} ⟩) → i ≡ j
        equality-or-contradiction i j refute with lem (i ≈ˢ j)
        ... | yes equal = equality-reflects i j equal
        ... | no different = ⊥*-rec (refute different)

        equality-along : (p t u v w : S) → t ≡ v → u ≡ w
          → ⟨ EqForce B R z p t u ⟩ → ⟨ EqForce B R z p v w ⟩
        equality-along p t u v w left right = subst ⟨_⟩ (cong₂ (EqForce B R z p) left right)

        agreement-renaming : ∀ {n m} (ρ : Fin n → Fin m) (W G I J : Fin n)
          → renameFo ρ (rowAgreementAt {K = K} W G I J)
            ≡ rowAgreementAt (ρ W) (ρ G) (ρ I) (ρ J)
        agreement-renaming ρ W G I J = cong (∀̇∈ (var (ρ W)))
          (cong₂ iff (entry-renaming (liftρ ρ) (suc I) zero (suc G))
            (entry-renaming (liftρ ρ) (suc J) zero (suc G)))

        renamed-forcing : ∀ {n m} (ρ : Fin n → Fin m) (φ : Formula K n) (ψ : Formula K m)
          → renameFo ρ φ ≡ ψ → (δ : Vec S m) (γ : Vec S n)
          → ((k : Fin n) → lookup (ρ k) δ ≡ lookup k γ) → (p : S)
          → Forces ψ δ p ≡ Forces φ γ p
        renamed-forcing ρ φ ψ same δ γ agree p =
          cong (λ θ → Forces θ δ p) (sym same) ∙ Renaming.forces-rename ρ φ δ γ agree p

        agreement-extend : ∀ {n} (W G I J : Fin n) (γ : Vec S n) (D E p : S)
          → Forces (rowAgreementAt W G I J) γ p
            ≡ Forces (rowAgreementAt (suc (suc W)) (suc (suc G)) (suc (suc I)) (suc (suc J))) (D ∷ E ∷ γ) p
        agreement-extend W G I J γ D E p = sym
          (renamed-forcing (λ k → suc (suc k)) (rowAgreementAt W G I J)
            (rowAgreementAt (suc (suc W)) (suc (suc G)) (suc (suc I)) (suc (suc J)))
            (agreement-renaming (λ k → suc (suc k)) W G I J) (D ∷ E ∷ γ) γ (λ k → refl) p)

      abstract
        fiber-equality-at : ∀ {n} (W G I J D E : Fin n) (γ : Vec S n) → Named γ
          → (i j p : S) → ⟨ i ∈ˢ κ ⟩ → ⟨ j ∈ˢ κ ⟩
          → lookup W γ ≡ Checks.check b Naturals.ω → lookup G γ ≡ Graph.graph-name
          → lookup I γ ≡ Checks.check b i → lookup J γ ≡ Checks.check b j
          → lookup D γ ≡ Family.row-name i → lookup E γ ≡ Family.row-name j
          → ⟨ Positive B z p ⟩ → ⟨ Forces (rowAgreementAt W G I J) γ p ⟩
          → ⟨ EqForce B R z p (Family.row-name i) (Family.row-name j) ⟩
        fiber-equality-at W G I J D E γ named i j p hi hj atW atG atI atJ atD atE positive agree =
          equality-along p (lookup D γ) (lookup E γ) (Family.row-name i) (Family.row-name j) atD atE
            (Rules.fiber-equality W G I J D E γ named p positive
              (to-rules (relationFiberAt W G I D) γ p
                (Rows.fiber W G I D γ named i p hi atW atG atI atD positive))
              (to-rules (relationFiberAt W G J E) γ p
                (Rows.fiber W G J E γ named j p hj atW atG atJ atE positive))
              (to-rules (rowAgreementAt W G I J) γ p agree))

        row-equality-along : ∀ {n m} (ρ : Fin n → Fin m) (W G I J : Fin n) (D E : Fin m)
          → (γ : Vec S n) (δ : Vec S m) → Named δ
          → (i j p : S) → ⟨ i ∈ˢ κ ⟩ → ⟨ j ∈ˢ κ ⟩
          → lookup (ρ W) δ ≡ Checks.check b Naturals.ω → lookup (ρ G) δ ≡ Graph.graph-name
          → lookup (ρ I) δ ≡ Checks.check b i → lookup (ρ J) δ ≡ Checks.check b j
          → lookup D δ ≡ Family.row-name i → lookup E δ ≡ Family.row-name j
          → ((k : Fin n) → lookup (ρ k) δ ≡ lookup k γ)
          → ⟨ Positive B z p ⟩ → ⟨ Forces (rowAgreementAt W G I J) γ p ⟩
          → ⟨ EqForce B R z p (Family.row-name i) (Family.row-name j) ⟩
        row-equality-along ρ W G I J D E γ δ named i j p hi hj atW atG atI atJ atD atE agrees positive agree =
          fiber-equality-at (ρ W) (ρ G) (ρ I) (ρ J) D E δ named i j p hi hj
            atW atG atI atJ atD atE positive
            (subst {x = Forces (rowAgreementAt W G I J) γ p}
              {y = Forces (rowAgreementAt (ρ W) (ρ G) (ρ I) (ρ J)) δ p} ⟨_⟩
              (sym (renamed-forcing ρ (rowAgreementAt W G I J)
                (rowAgreementAt (ρ W) (ρ G) (ρ I) (ρ J))
                (agreement-renaming ρ W G I J) δ γ agrees p)) agree)

        row-equality : ∀ {n} (W G I J : Fin n) (γ : Vec S n) → Named γ
          → (i j p : S) → ⟨ i ∈ˢ κ ⟩ → ⟨ j ∈ˢ κ ⟩
          → lookup W γ ≡ Checks.check b Naturals.ω → lookup G γ ≡ Graph.graph-name
          → lookup I γ ≡ Checks.check b i → lookup J γ ≡ Checks.check b j
          → ⟨ Positive B z p ⟩ → ⟨ Forces (rowAgreementAt W G I J) γ p ⟩
          → ⟨ EqForce B R z p (Family.row-name i) (Family.row-name j) ⟩
        row-equality {n} W G I J γ named i j p hi hj atW atG atI atJ positive agree =
          row-equality-along (λ k → suc (suc k)) W G I J zero (suc zero) γ δ namedδ
            i j p hi hj atW atG atI atJ refl refl (λ k → refl) positive agree

          where
          δ : Vec S (suc (suc n))
          δ = Family.row-name i ∷ Family.row-name j ∷ γ

          namedδ : Named δ
          namedδ = named-cons (Family.row-name j ∷ γ)
            (named-cons γ named (Family.row-name j) (Family.row-valid j))
            (Family.row-name i) (Family.row-valid i)

        indices-equal : ∀ {n} (W G I J : Fin n) (γ : Vec S n) → Named γ
          → (i j p : S) → ⟨ i ∈ˢ κ ⟩ → ⟨ j ∈ˢ κ ⟩
          → lookup W γ ≡ Checks.check b Naturals.ω → lookup G γ ≡ Graph.graph-name
          → lookup I γ ≡ Checks.check b i → lookup J γ ≡ Checks.check b j
          → ⟨ Positive B z p ⟩ → ⟨ Forces (rowAgreementAt W G I J) γ p ⟩ → i ≡ j
        indices-equal W G I J γ named i j p hi hj atW atG atI atJ positive agree =
          equality-or-contradiction i j (λ different → Family.distinct-rows i j hi hj
            (λ equal → ⊥₀-rec (different equal)) p positive
            (row-equality W G I J γ named i j p hi hj atW atG atI atJ positive agree))

        check-equality : ∀ {n} (I J : Fin n) (γ : Vec S n) (i j p : S)
          → lookup I γ ≡ Checks.check b i → lookup J γ ≡ Checks.check b j → i ≡ j
          → ⟨ Positive B z p ⟩ → ⟨ Forces (var I ≐ var J) γ p ⟩
        check-equality I J γ i j p atI atJ equal positive = subst ⟨_⟩
          (sym (Compiled.eq-reading (var I) (var J) γ p
            ∙ cong₂ (EqForce B R z p) atI (atJ ∙ cong (Checks.check b) (sym equal))))
          (Atomic.reflexive p (Checks.check b i) (fst positive) (Checks.check-name B b i hb))

        index-implication : ∀ {n} (W G I J : Fin n) (γ : Vec S n) → Named γ
          → (i j p : S) → ⟨ i ∈ˢ κ ⟩ → ⟨ j ∈ˢ κ ⟩
          → lookup W γ ≡ Checks.check b Naturals.ω → lookup G γ ≡ Graph.graph-name
          → lookup I γ ≡ Checks.check b i → lookup J γ ≡ Checks.check b j
          → ⟨ Forces (rowAgreementAt W G I J ⇒̇ (var I ≐ var J)) γ p ⟩
        index-implication W G I J γ named i j p hi hj atW atG atI atJ =
          from-inference (rowAgreementAt W G I J ⇒̇ (var I ≐ var J)) γ p
            (Inference.implication-intro (rowAgreementAt W G I J) (var I ≐ var J) γ p
              (λ q hq same → to-inference (var I ≐ var J) γ q
                (check-equality I J γ i j q atI atJ
                  (indices-equal W G I J γ named i j q hi hj atW atG atI atJ
                    (fst hq , fst (snd hq)) (from-inference (rowAgreementAt W G I J) γ q same))
                  (fst hq , fst (snd hq)))))

        index-formula : ∀ {n} (W G I J : Fin n) (γ : Vec S n) → Named γ
          → (i j p : S) → ⟨ i ∈ˢ κ ⟩ → ⟨ j ∈ˢ κ ⟩
          → lookup W γ ≡ Checks.check b Naturals.ω → lookup G γ ≡ Graph.graph-name
          → lookup I γ ≡ Checks.check b i → lookup J γ ≡ Checks.check b j
          → (φ : Formula K n) → φ ≡ (rowAgreementAt W G I J ⇒̇ (var I ≐ var J))
          → ⟨ Forces φ γ p ⟩
        index-formula W G I J γ named i j p hi hj atW atG atI atJ φ same = subst
          {x = Forces (rowAgreementAt W G I J ⇒̇ (var I ≐ var J)) γ p} {y = Forces φ γ p} ⟨_⟩
          (cong (λ ψ → Forces ψ γ p) (sym same))
          (index-implication W G I J γ named i j p hi hj atW atG atI atJ)

        separated-rows : ∀ {n} (A W G : Fin n) (γ : Vec S n) → Named γ
          → (p : S) → lookup A γ ≡ Checks.check b κ
          → lookup W γ ≡ Checks.check b Naturals.ω → lookup G γ ≡ Graph.graph-name
          → ⟨ Positive B z p ⟩ → ⟨ Forces (separatedRowsAt A W G) γ p ⟩
        separated-rows A W G γ named p atA atW atG positive =
          universal-formula A γ named κ atA (inner-body A W G) (separatedRowsAt A W G)
            (separated-spelling A W G) p positive
            (λ i hi → universal-formula (suc A) (Checks.check b i ∷ γ)
              (named-cons γ named (Checks.check b i) (Checks.check-name B b i hb)) κ atA
              (indices-body (suc (suc W)) (suc (suc G)) (suc zero) zero)
              (inner-body A W G) (inner-body-reading A W G) p positive
              (λ j hj → index-formula (suc (suc W)) (suc (suc G)) (suc zero) zero
                (Checks.check b j ∷ Checks.check b i ∷ γ)
                (named-cons (Checks.check b i ∷ γ)
                  (named-cons γ named (Checks.check b i) (Checks.check-name B b i hb))
                  (Checks.check b j) (Checks.check-name B b j hb))
                i j p hi hj atW atG refl refl
                (indices-body (suc (suc W)) (suc (suc G)) (suc zero) zero)
                (indices-body-reading (suc (suc W)) (suc (suc G)) (suc zero) zero)))

        power-injection : ∀ {n} (A W G : Fin n) (γ : Vec S n) → Named γ
          → (p : S) → lookup A γ ≡ Checks.check b κ
          → lookup W γ ≡ Checks.check b Naturals.ω → lookup G γ ≡ Graph.graph-name
          → ⟨ Positive B z p ⟩ → ⟨ Forces (powerInjectionAt A W) γ p ⟩
        power-injection A W G γ named p atA atW atG positive =
          from-rules (powerInjectionAt A W) γ p
            (Rules.separated-injection A W G γ named p positive
              (to-rules (separatedRowsAt A W G) γ p
                (separated-rows A W G γ named p atA atW atG positive)))
