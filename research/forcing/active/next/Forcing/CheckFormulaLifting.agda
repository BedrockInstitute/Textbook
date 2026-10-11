{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CheckFormulaLifting {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( isSheaf; ⟨_⟩♯; module Connectives )
open import FOL.Syntax using ( Formula )
open import FOL.LevyHierarchy using ( Δ₀ )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import FOL.Manipulation.Renaming using ( renameFo )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.OrdinaryOperations
import Forcing.OrdinaryInduction
import Forcing.CheckAbsoluteness
import Forcing.FormulaCode
import Forcing.FormulaConstantMapping

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}

private
  empty-interpretation : ⊥₀ → S
  empty-interpretation ()

module Ground = At ⊥₀ empty-interpretation using ( _⊨_ )

module FromZFC (model : OrdinaryZFC) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model sheafS using ( extensional; hasCollection; hasPair; hasPower; hasSeparation; hasUnion )
  private module Induction = Forcing.OrdinaryInduction.FromZFC 𝒮 model sheafS nr using ( membership-induction )
  private module Absoluteness = Forcing.CheckAbsoluteness.WithOperations 𝒮 equality-reflects equality-realizes Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower Induction.membership-induction Sets.hasCollection sheafS using ( module AtOrder; module Checks )
  module Checks = Absoluteness.Checks using ( check; checked; check-name )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) (b : S) (hb : ⟨ b ∈ˢ B ⟩♯) where

    private module Canonical = Absoluteness.AtOrder B R z order b hb using ( names; names-lookup; module WithConstants )
    private module Delta = Canonical.WithConstants ⊥₀ empty-interpretation using ( agreement; module Compiled )
    private module Constants = Forcing.FormulaConstantMapping.AtParameters 𝒮 B R z using ( module Along; module WithConstants )

    module WithConstants {κ} (K : Type κ) (ι : K → S) where

      empty-map : ⊥₀ → K
      empty-map ()

      private module Mapping = Constants.Along ⊥₀ K empty-map ι using ( forcing-mapping; module Target )
      private module Renaming = Forcing.FormulaCode.Parameters.WithConstants 𝒮 B R z K ι using ( forces-rename )
      module Compiled = Mapping.Target using ( Forces )
      open Compiled using ( Forces )

      private
        abstract
          checked-forcing : ∀ {n} (φ : Formula ⊥₀ n) → Δ₀ φ → (η : Vec S n) (p : S)
            → ⟨ Below B R z p b ⟩♯ → ⟨ Ground._⊨_ η φ ⟩♯
            → ⟨ Delta.Compiled.Forces φ (Canonical.names η) p ⟩♯
          checked-forcing φ bounded η p below = subst
            {x = Ground._⊨_ η φ} {y = Delta.Compiled.Forces φ (Canonical.names η) p} ⟨_⟩♯
            (sym (Delta.agreement nr φ bounded η p below))

          map-forcing : ∀ {n} (φ : Formula ⊥₀ n) (ψ : Formula K n)
            → mapFo empty-map φ ≡ ψ → (γ : Vec S n) (p : S)
            → ⟨ Delta.Compiled.Forces φ γ p ⟩♯ → ⟨ Forces ψ γ p ⟩♯
          map-forcing φ ψ same γ p = subst
            {x = Delta.Compiled.Forces φ γ p} {y = Forces ψ γ p} ⟨_⟩♯
            (Constants.WithConstants.interpretation-agreement ⊥₀
              (λ c → Checks.check b (empty-interpretation c)) (λ c → ι (empty-map c))
              (λ ()) φ γ p
              ∙ sym (Mapping.forcing-mapping φ γ p)
              ∙ cong (λ χ → Forces χ γ p) same)

      abstract
        lift-checks : ∀ {n} (φ : Formula ⊥₀ n) → Δ₀ φ → (η : Vec S n)
          → (ψ : Formula K n) → mapFo empty-map φ ≡ ψ → (p : S)
          → ⟨ Below B R z p b ⟩♯ → ⟨ Ground._⊨_ η φ ⟩♯
          → ⟨ Forces ψ (Canonical.names η) p ⟩♯
        lift-checks φ bounded η ψ same p below ground =
          map-forcing φ ψ same (Canonical.names η) p (checked-forcing φ bounded η p below ground)

        lift-renamed : ∀ {n m} (φ : Formula ⊥₀ n) → Δ₀ φ → (η : Vec S n)
          → (ρ : Fin n → Fin m) (ψ : Formula K m)
          → renameFo ρ (mapFo empty-map φ) ≡ ψ → (γ : Vec S m)
          → ((i : Fin n) → lookup (ρ i) γ ≡ Checks.check b (lookup i η)) → (p : S)
          → ⟨ Below B R z p b ⟩♯ → ⟨ Ground._⊨_ η φ ⟩♯ → ⟨ Forces ψ γ p ⟩♯
        lift-renamed φ bounded η ρ ψ same γ agree p below ground = subst
          {x = Forces (renameFo ρ (mapFo empty-map φ)) γ p} {y = Forces ψ γ p} ⟨_⟩♯
          (cong (λ χ → Forces χ γ p) same)
          (subst {x = Forces (mapFo empty-map φ) (Canonical.names η) p}
            {y = Forces (renameFo ρ (mapFo empty-map φ)) γ p} ⟨_⟩♯
            (sym (Renaming.forces-rename ρ (mapFo empty-map φ) γ (Canonical.names η)
              (λ i → agree i ∙ sym (Canonical.names-lookup η i)) p))
            (lift-checks φ bounded η (mapFo empty-map φ) refl p below ground))
