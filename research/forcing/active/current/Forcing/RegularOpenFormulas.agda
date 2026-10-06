{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.RegularOpenFormulas {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax
  using ( Formula; Term; con; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Semantics 𝒮 using ( module At )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce; MemForce )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.FormulaForcingClauses
import Forcing.FormulaRegularity
import Forcing.FormulaCongruence
import Forcing.RegularOpenPredicateTransport
import Forcing.RegularOpenMembership

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module Transports = Forcing.RegularOpenPredicateTransport.FromZFC 𝒮 model lem using ( module AtOrder )
  private module Atomic = Forcing.RegularOpenMembership.FromZFC 𝒮 model lem using ( module AtOrder )
  private module Regulars = Forcing.FormulaRegularity.FromZFC 𝒮 model using ( module AtOrder )
  private module Congruences = Forcing.FormulaCongruence.FromZFC 𝒮 model using ( module AtOrder )

  module AtOrder (P T w : S) (given : ConditionOrder P T w) where

    module Logic = Transports.AtOrder P T w given
    module Membership = Atomic.AtOrder P T w given using ( membership; module Comparison )
    module Equality = Membership.Comparison using ( equality )
    module Names = Logic.Names
    module Target = Logic.Target using ( Lower; Neg; below-refl; neg-lower )
    module Source = Logic.Source using ( Neg )
    open Names using ( B; R; z; order; to-boolean; from-boolean; to-boolean-valid )
    open Names.Density using ( principal; principal-member; principal-positive )
    private module Regular = Regulars.AtOrder B R z order using ( module Logic; module WithConstants )
    private module Congruence = Congruences.AtOrder B R z order using ( module WithConstants )

    image : ∀ {n} → Vec S n → Vec S n
    image [] = []
    image (x ∷ γ) = to-boolean x ∷ image γ

    image-lookup : ∀ {n} (γ : Vec S n) (i : Fin n) → lookup i (image γ) ≡ to-boolean (lookup i γ)
    image-lookup (x ∷ γ) zero = refl
    image-lookup (x ∷ γ) (suc i) = image-lookup γ i

    Named : ∀ {n} → S → Vec S n → Type ℓ
    Named A γ = ∀ i → ⟨ Name A (lookup i γ) ⟩

    push : ∀ {n} (A : S) (γ : Vec S n) → Named A γ → (x : S) → ⟨ Name A x ⟩ → Named A (x ∷ γ)
    push A γ named x hx zero = hx
    push A γ named x hx (suc i) = named i

    image-named : ∀ {n} (γ : Vec S n) → Named B (image γ)
    image-named γ i = subst (λ x → ⟨ Name B x ⟩) (sym (image-lookup γ i)) (to-boolean-valid (lookup i γ))

    module WithConstants {κ} (K : Type κ) (ι : K → S)
      (constants : (c : K) → ⟨ Name P (ι c) ⟩) where

      module OldClauses = Forcing.FormulaForcingClauses.AtParameters.WithConstants 𝒮 P T w K ι using ( disjunction-reading; existential-reading; implication-reading; universal-reading; module Compiled )
      module NewClauses = Forcing.FormulaForcingClauses.AtParameters.WithConstants 𝒮 B R z K (λ c → to-boolean (ι c)) using ( disjunction-reading; existential-reading; implication-reading; universal-reading; module Compiled )
      module Old = OldClauses.Compiled using ( Forces; eq-reading; mem-reading; weaken )
      module New = NewClauses.Compiled using ( Forces; eq-reading; mem-reading )
      private module OldTerms = At K ι using ( ⟦_⟧ )
      private module NewTerms = At K (λ c → to-boolean (ι c)) using ( ⟦_⟧ )
      private module FormulaRegular = Regular.WithConstants K (λ c → to-boolean (ι c)) (λ c → to-boolean-valid (ι c)) using ( regular )
      private module FormulaCongruence = Congruence.WithConstants K (λ c → to-boolean (ι c)) (λ c → to-boolean-valid (ι c)) using ( forces-congr-below )

      Comparison : ∀ {n} → Formula K n → Vec S n → Type (ℓ-suc ℓ)
      Comparison φ γ = Logic.Agreement (Old.Forces φ γ) (New.Forces φ (image γ))

      term-image : ∀ {n} (t : Term K n) (γ : Vec S n)
        → NewTerms.⟦ t ⟧ (image γ) ≡ to-boolean (OldTerms.⟦ t ⟧ γ)
      term-image (con c) γ = refl
      term-image (var i) γ = image-lookup γ i

      term-name : ∀ {n} (t : Term K n) (γ : Vec S n) → Named P γ → ⟨ Name P (OldTerms.⟦ t ⟧ γ) ⟩
      term-name (con c) γ named = constants c
      term-name (var i) γ named = named i

      forcing-lower : ∀ {n} (φ : Formula K n) (δ : Vec S n) → Named B δ → ⟨ Target.Lower (New.Forces φ δ) ⟩
      forcing-lower φ δ named = Regular.Logic.Regular.lower (FormulaRegular.regular φ δ named)

      abstract
        opaque
         unfolding Old.Forces New.Forces
         membership : ∀ {n} (t u : Term K n) (γ : Vec S n) → Named P γ → Comparison (t ∈̇ u) γ
         membership t u γ named p hp = Old.mem-reading t u γ p
           ∙ Membership.membership (OldTerms.⟦ t ⟧ γ) (OldTerms.⟦ u ⟧ γ)
             (term-name t γ named) (term-name u γ named) p hp
           ∙ cong₂ (MemForce B R z (principal p)) (sym (term-image t γ)) (sym (term-image u γ))
           ∙ sym (New.mem-reading t u (image γ) (principal p))

         equality : ∀ {n} (t u : Term K n) (γ : Vec S n) → Named P γ → Comparison (t ≐ u) γ
         equality t u γ named p hp = Old.eq-reading t u γ p
           ∙ Equality.equality (OldTerms.⟦ t ⟧ γ) (OldTerms.⟦ u ⟧ γ)
             (term-name t γ named) (term-name u γ named) p hp
           ∙ cong₂ (EqForce B R z (principal p)) (sym (term-image t γ)) (sym (term-image u γ))
           ∙ sym (New.eq-reading t u (image γ) (principal p))

         representative : ∀ {n} (φ : Formula K (suc n)) (δ : Vec S n) → Named B δ
           → Logic.Invariant (λ x → New.Forces φ (x ∷ δ))
         representative {n} φ δ named x hx p hp = FormulaCongruence.forces-congr-below φ
           (Logic.Roundtrip.Stages.roundtrip x ∷ δ) (x ∷ δ)
           (push B δ named (Logic.Roundtrip.Stages.roundtrip x) (to-boolean-valid (from-boolean x)))
           (push B δ named x hx) p (fst hp) equated p (Target.below-refl p (fst hp) (snd hp))
           where
           equated : (i : Fin (suc n)) → ⟨ EqForce B R z p
             (lookup i (Logic.Roundtrip.Stages.roundtrip x ∷ δ)) (lookup i (x ∷ δ)) ⟩
           equated zero = Logic.Roundtrip.equality x hx p (fst hp)
           equated (suc i) = Logic.Match.TargetAtomic.reflexive p (lookup i δ) (fst hp) (named i)

         implication : ∀ {n} (φ ψ : Formula K n) (γ : Vec S n)
           → Comparison φ γ → Comparison ψ γ → Comparison (φ ⇒̇ ψ) γ
         implication φ ψ γ left right p hp = OldClauses.implication-reading φ ψ γ p
           ∙ Logic.negative (λ q → F q ⊓ Source.Neg H q) (λ q → G q ⊓ Target.Neg I q)
             (Logic.conjunction-lower G (Target.Neg I) (forcing-lower φ (image γ) (image-named γ)) (Target.neg-lower I))
             (Logic.conjunction F G (Source.Neg H) (Target.Neg I) left
               (Logic.negative H I (forcing-lower ψ (image γ) (image-named γ)) right)) p hp
           ∙ sym (NewClauses.implication-reading φ ψ (image γ) (principal p))
           where
           F G H I : S → hProp ℓ
           F = Old.Forces φ γ
           G = New.Forces φ (image γ)
           H = Old.Forces ψ γ
           I = New.Forces ψ (image γ)

         disjunction : ∀ {n} (φ ψ : Formula K n) (γ : Vec S n)
           → Comparison φ γ → Comparison ψ γ → Comparison (φ ∨̇ ψ) γ
         disjunction φ ψ γ left right p hp = OldClauses.disjunction-reading φ ψ γ p
           ∙ Logic.negative (λ q → Source.Neg F q ⊓ Source.Neg H q)
             (λ q → Target.Neg G q ⊓ Target.Neg I q)
             (Logic.conjunction-lower (Target.Neg G) (Target.Neg I) (Target.neg-lower G) (Target.neg-lower I))
             (Logic.conjunction (Source.Neg F) (Target.Neg G) (Source.Neg H) (Target.Neg I)
               (Logic.negative F G (forcing-lower φ (image γ) (image-named γ)) left)
               (Logic.negative H I (forcing-lower ψ (image γ) (image-named γ)) right)) p hp
           ∙ sym (NewClauses.disjunction-reading φ ψ (image γ) (principal p))
           where
           F G H I : S → hProp ℓ
           F = Old.Forces φ γ
           G = New.Forces φ (image γ)
           H = Old.Forces ψ γ
           I = New.Forces ψ (image γ)

         universal : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n)
           → ((x : S) → ⟨ Name P x ⟩ → Comparison φ (x ∷ γ)) → Comparison (∀̇ φ) γ
         universal φ γ family p hp = OldClauses.universal-reading φ γ p
           ∙ Logic.all (λ x → Old.Forces φ (x ∷ γ)) (λ x → New.Forces φ (x ∷ image γ)) family
             (representative φ (image γ) (image-named γ)) p hp
           ∙ sym (NewClauses.universal-reading φ (image γ) (principal p))

         existential : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n)
           → ((x : S) → ⟨ Name P x ⟩ → Comparison φ (x ∷ γ)) → Comparison (∃̇ φ) γ
         existential φ γ family p hp = OldClauses.existential-reading φ γ p
           ∙ Logic.negative (Logic.AllSource (λ x → Source.Neg (F x))) (Logic.AllTarget (λ x → Target.Neg (G x)))
             (Logic.all-lower (λ x → Target.Neg (G x)) (λ x hx → Target.neg-lower (G x)))
             (Logic.all (λ x → Source.Neg (F x)) (λ x → Target.Neg (G x))
               (λ x hx → Logic.negative (F x) (G (to-boolean x))
                 (forcing-lower φ (image (x ∷ γ)) (image-named (x ∷ γ))) (family x hx))
               (Logic.negative-invariant G (representative φ (image γ) (image-named γ)))) p hp
           ∙ sym (NewClauses.existential-reading φ (image γ) (principal p))
           where
           F G : S → S → hProp ℓ
           F x = Old.Forces φ (x ∷ γ)
           G x = New.Forces φ (x ∷ image γ)

      opaque
       unfolding Old.Forces New.Forces
       agreement : ∀ {n} (φ : Formula K n) (γ : Vec S n) → Named P γ → Comparison φ γ
       agreement (t ∈̇ u) γ named = membership t u γ named
       agreement (t ≐ u) γ named = equality t u γ named
       agreement (φ ∧̇ ψ) γ named p hp = cong₂ _⊓_ (agreement φ γ named p hp) (agreement ψ γ named p hp)
       agreement (φ ∨̇ ψ) γ named = disjunction φ ψ γ (agreement φ γ named) (agreement ψ γ named)
       agreement (φ ⇒̇ ψ) γ named = implication φ ψ γ (agreement φ γ named) (agreement ψ γ named)
       agreement ⊥̇ γ named p hp = refl
       agreement (∃̇ φ) γ named = existential φ γ (λ x hx → agreement φ (x ∷ γ) (push P γ named x hx))
       agreement (∀̇ φ) γ named = universal φ γ (λ x hx → agreement φ (x ∷ γ) (push P γ named x hx))
       agreement (∀̇∈ t φ) γ named = universal ((var zero ∈̇ Old.weaken t) ⇒̇ φ) γ
         (λ x hx → implication (var zero ∈̇ Old.weaken t) φ (x ∷ γ)
           (membership (var zero) (Old.weaken t) (x ∷ γ) (push P γ named x hx))
           (agreement φ (x ∷ γ) (push P γ named x hx)))
       agreement (∃̇∈ t φ) γ named = existential ((var zero ∈̇ Old.weaken t) ∧̇ φ) γ
         (λ x hx p hp → cong₂ _⊓_
           (membership (var zero) (Old.weaken t) (x ∷ γ) (push P γ named x hx) p hp)
           (agreement φ (x ∷ γ) (push P γ named x hx) p hp))
