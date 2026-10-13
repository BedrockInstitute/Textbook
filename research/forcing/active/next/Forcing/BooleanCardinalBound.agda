{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure; stableTruth )

module Forcing.BooleanCardinalBound {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; ∃̇_; ¬̇_ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.FunctionSyntax 𝒮 using ( injectionAt; cardinalLEAt; CardinalLE )
open import Forcing.ChainCondition 𝒮 using ( CountableChainCondition )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Lattice; Complement; CodedComplete )
import Forcing.BooleanInjectionBound
import Forcing.OrdinaryOperations
import Forcing.CheckForcing
import Forcing.BooleanOrder
import Forcing.ConditionOrder
import Forcing.ProductBounds
import Forcing.FormulaInference
import Forcing.FormulaRegularity
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; rec¬¬ )

open ZFStructure 𝒮 using ( S; _∈ˢ_ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional )
  module Checks = Forcing.CheckForcing.FromZFC 𝒮 model describes using ( check; checked; check-name )
  private module Products = Forcing.ProductBounds.FromZFC 𝒮 model describes using ( cartesian )
  open Products public using ( cartesian )

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L)
    (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))) where

    private
      z : S
      z = fst (Lattice.⊥ᴮ L)

    module Order = Forcing.BooleanOrder.FromReading 𝒮 B R L Sets.extensional (OrdinaryZFC.equality-realizes model) reading using ( order )
    module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z Order.order using ( below-refl; below-trans )
    private module Regularity = Forcing.FormulaRegularity.FromZFC.AtOrder 𝒮 model describes B R z Order.order using ( module WithConstants )

    module WithBase (b : S) (hb : ⟨ b ∈ˢ B ⟩♯) where

      module WithConstants {κ} (K : Type κ) (ν : K → Σ[ t ∶ S ] ⟨ Name B t ⟩♯) where

        private module Bound = Forcing.BooleanInjectionBound.FromZFC.AtAlgebra.WithBase.WithConstants 𝒮 model describes B L Cm Kc R reading b hb K ν using ( module Compiled; injection-bound )
        private module Formulas = Regularity.WithConstants K (λ c → fst (ν c)) (λ c → snd (ν c)) using ( Named )
        module Inference = Forcing.FormulaInference.AtOrder.WithConstants 𝒮 B R z Order.order K (λ c → fst (ν c)) using ( existential-density; module Compiled )
        module Compiled = Bound.Compiled using ( Forces )
        open Compiled using ( Forces )
        open Formulas using ( Named )

        opaque
          injection-body : ∀ {n} → Fin n → Fin n → Formula K (suc n)
          injection-body A D = injectionAt (suc A) (suc D) zero

          injection-body-reading : ∀ {n} (A D : Fin n)
            → injection-body A D ≡ injectionAt (suc A) (suc D) zero
          injection-body-reading A D = refl

        private
          named-cons : ∀ {n} (γ : Vec S n) → Named γ → (x : S) → ⟨ Name B x ⟩♯ → Named (x ∷ γ)
          named-cons γ named x hx zero = hx
          named-cons γ named x hx (suc i) = named i

          cardinal-spelling : ∀ {n} (A D : Fin n)
            → cardinalLEAt {K = K} A D ≡ ∃̇ (injection-body A D)
          cardinal-spelling A D = cong ∃̇_ (sym (injection-body-reading A D))

          existential-elim : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) (p : S)
            → ⟨ Positive B z p ⟩♯ → (P : Ω♯ (ℓ-suc ℓ))
            → ((q : S) → ⟨ Below B R z q p ⟩♯ → (x : S) → ⟨ Name B x ⟩♯
              → ⟨ Forces φ (x ∷ γ) q ⟩♯ → ⟨ P ⟩♯)
            → ⟨ Forces (∃̇ φ) γ p ⟩♯ → ⟨ P ⟩♯
          existential-elim φ γ p positive P step forced = rec¬¬ P
            (λ { (q , below , found) → rec¬¬ P
              (λ { (x , hx , body) → step q below x hx body }) found })
            (Inference.existential-density φ γ p forced p
              (Conditions.below-refl p (fst positive) (snd positive)))

          negative-intro : ∀ {n} (φ : Formula K n) (γ : Vec S n) (p : S)
            → ((q : S) → ⟨ Below B R z q p ⟩♯ → ⟨ Forces φ γ q ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯)
            → ⟨ Forces (¬̇ φ) γ p ⟩♯
          negative-intro φ γ p step = subst ⟨_⟩♯ (sym (Inference.Compiled.negative-reading φ γ p)) step

        private
          formula-bound : ∀ {n} (A D F : Fin n) (γ : Vec S n) → Named γ → (X Y p μ κ : S)
            → lookup A γ ≡ Checks.check b X → lookup D γ ≡ Checks.check b Y
            → ⟨ Below B R z p b ⟩♯ → (φ : Formula K n) → φ ≡ injectionAt A D F
            → ⟨ Forces φ γ p ⟩♯ → ⟨ CountableChainCondition μ B R z ⟩♯ → ⟨ CardinalLE Y κ ⟩♯
            → ⟨ CardinalLE X (cartesian κ μ) ⟩♯
          formula-bound A D F γ named X Y p μ κ atA atD below φ same forced chain indexed =
            Bound.injection-bound A D F γ named X Y p μ κ atA atD below
              (subst {x = Forces φ γ p} {y = Forces (injectionAt A D F) γ p} ⟨_⟩♯
                (cong (λ ψ → Forces ψ γ p) same) forced) chain indexed

        abstract
          cardinal-bound : ∀ {n} (A D : Fin n) (γ : Vec S n) → Named γ → (X Y p μ κ : S)
            → lookup A γ ≡ Checks.check b X → lookup D γ ≡ Checks.check b Y
            → ⟨ Below B R z p b ⟩♯ → ⟨ Forces (cardinalLEAt A D) γ p ⟩♯
            → ⟨ CountableChainCondition μ B R z ⟩♯ → ⟨ CardinalLE Y κ ⟩♯
            → ⟨ CardinalLE X (cartesian κ μ) ⟩♯
          cardinal-bound A D γ named X Y p μ κ atA atD below forced chain indexed =
            existential-elim (injection-body A D) γ p
              (fst below , fst (snd below)) (CardinalLE X (cartesian κ μ))
              (λ q hq f hf injection → formula-bound (suc A) (suc D) zero
                (f ∷ γ) (named-cons γ named f hf) X Y q μ κ atA atD
                (Conditions.below-trans b p q hb hq below) (injection-body A D)
                (injection-body-reading A D) injection chain indexed)
              (subst {x = Forces (cardinalLEAt A D) γ p} {y = Forces (∃̇ (injection-body A D)) γ p} ⟨_⟩♯
                (cong (λ φ → Forces φ γ p) (cardinal-spelling A D)) forced)

          non-cardinality-forcing : ∀ {n} (A D : Fin n) (γ : Vec S n) → Named γ → (X Y p μ κ : S)
            → lookup A γ ≡ Checks.check b X → lookup D γ ≡ Checks.check b Y
            → ⟨ Below B R z p b ⟩♯ → ⟨ CountableChainCondition μ B R z ⟩♯ → ⟨ CardinalLE Y κ ⟩♯
            → (⟨ CardinalLE X (cartesian κ μ) ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯)
            → ⟨ Forces (¬̇ cardinalLEAt A D) γ p ⟩♯
          non-cardinality-forcing A D γ named X Y p μ κ atA atD below chain indexed absent =
            negative-intro (cardinalLEAt A D) γ p (λ q hq forced → absent
              (cardinal-bound A D γ named X Y q μ κ atA atD
                (Conditions.below-trans b p q hb hq below) forced chain indexed))
