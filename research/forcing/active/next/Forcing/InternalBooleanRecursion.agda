{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.InternalBooleanRecursion {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _∧̇_; _∨̇_; _⇒̇_; ∃̇_; ∀̇_; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement )
open import Forcing.RecursionSyntax 𝒮 using ( Result; module WithRelation )
import Forcing.OrdinaryOperations
import Forcing.InternalBooleanChains
import Forcing.InternalBooleanDecision
import Forcing.RecursionRange
import Forcing.AxiomSyntax

open import Forcing.Extraction 𝒮 using ( rec≡; DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( extensional; hasSeparation )

  module WithPredecessors (ρ : Formula S 2)
    (B : S) (L : Lattice B) (Cm : Complement B L) (seed : S) where

    open WithRelation ρ using ( Domain; Compatible; Operator; resultAt; result-reading )
    module Ranges = Forcing.RecursionRange.WithPredecessors 𝒮 ρ using ( RangeStep; range-step-reading; rangeStep; module FromTheory )
    module RangeValues = Ranges.FromTheory reflect realize models describes using ( operator; value; value-reading )
    module Chains = Forcing.InternalBooleanChains.WithSeparation.AtAlgebra
      𝒮 reflect Sets.extensional Sets.hasSeparation B L Cm using ( SeedMember; join; join-reading; module OnChain; Chain )
    module Decisions = Forcing.InternalBooleanDecision.WithSeparation.AtAlgebra
      𝒮 reflect realize Sets.extensional Sets.hasSeparation B L Cm using ( ComplementOf; Decides; IsUltrafilter; Next; coded-complement-unique; complementAt; next-reading; next-unique; next-good; nextFormula; StepGood; module Extension; module WithLEM )
    module NextValues = Decisions.WithLEM using ( next-exists )

    Joined : S → S → Ω♯ (ℓ-suc ℓ)
    Joined C H = ∀̃[ p ∶ S ]
      (((p ∈ˢ H) ⇒̃ ((p ∈ˢ B) ∧̃ Chains.SeedMember seed C p)) ∧̃
        (((p ∈ˢ B) ∧̃ Chains.SeedMember seed C p) ⇒̃ (p ∈ˢ H)))

    joinedMemberAt : ∀ {n} → Fin n → Fin n → Formula S n
    joinedMemberAt C p = (var p ∈̇ con seed) ∨̇
      (∃̇∈ (var C) (var (suc p) ∈̇ var zero))

    joinedAt : ∀ {n} → Fin n → Fin n → Formula S n
    joinedAt C H = ∀̇
      (((var zero ∈̇ var (suc H)) ⇒̇ ((var zero ∈̇ con B) ∧̇ joinedMemberAt (suc C) zero)) ∧̇
        (((var zero ∈̇ con B) ∧̇ joinedMemberAt (suc C) zero) ⇒̇ (var zero ∈̇ var (suc H))))

    joined-reading : ∀ {n} (C H : Fin n) (γ : Vec S n)
      → (γ ⊨ joinedAt C H) ≡ Joined (lookup C γ) (lookup H γ)
    joined-reading C H γ = Ω♯≡ (λ h → h) (λ h → h)

    joined-self : (C : S) → ⟨ Joined C (Chains.join seed C) ⟩♯
    joined-self C p = subst ⟨_⟩♯ (Chains.join-reading seed C p) ,
      subst ⟨_⟩♯ (sym (Chains.join-reading seed C p))

    joined-equality : (C H : S) → ⟨ Joined C H ⟩♯ → H ≡ Chains.join seed C
    joined-equality C H good = Sets.extensional (λ p → Ω♯≡
      (λ hp → subst ⟨_⟩♯ (sym (Chains.join-reading seed C p)) (fst (good p) hp))
      (λ hp → snd (good p) (subst ⟨_⟩♯ (Chains.join-reading seed C p) hp)))

    Step : S → S → S → Ω♯ (ℓ-suc ℓ)
    Step F x t = ∃̄[ C ∶ S ] Ranges.RangeStep F x C ∧̃
      (∃̄[ H ∶ S ] Joined C H ∧̃ Decisions.Next H x t)

    stepFormula : Formula S 3
    stepFormula = ∃̇
      (resultAt Ranges.rangeStep (suc (suc (suc zero))) (suc (suc zero)) zero ∧̇
        ∃̇ (joinedAt (suc zero) zero ∧̇
          resultAt Decisions.nextFormula zero (suc (suc (suc zero))) (suc (suc zero))))

    step-reading : (F x t : S) → Result stepFormula F x t ≡ Step F x t
    step-reading F x t = cong (λ P → ∃̄[ C ∶ S ] P C)
      (funExt (λ C → cong₂ _∧̃_
        (result-reading Ranges.rangeStep (suc (suc (suc zero))) (suc (suc zero)) zero
          (C ∷ t ∷ x ∷ F ∷ []) ∙ Ranges.range-step-reading F x C)
        (cong (λ P → ∃̄[ H ∶ S ] P H) (funExt (λ H → cong (Joined C H ∧̃_)
          (result-reading Decisions.nextFormula zero (suc (suc (suc zero))) (suc (suc zero))
            (H ∷ C ∷ t ∷ x ∷ F ∷ []) ∙ Decisions.next-reading H x t))))))

    step-total : (F x : S) → ⟨ x ∈ˢ B ⟩♯ → ⟨ ∃̄[ t ∶ S ] Step F x t ⟩♯
    step-total F x hx = map¬¬ (λ { (t , next) → t , ∣ C , range , ∣ H , joined-self C , next ∣¬¬ ∣¬¬ })
      (NextValues.next-exists H (x , hx))
      where
      C = RangeValues.value F x
      H = Chains.join seed C

      range : ⟨ Ranges.RangeStep F x C ⟩♯
      range z = subst ⟨_⟩♯ (RangeValues.value-reading F x z) ,
        subst ⟨_⟩♯ (sym (RangeValues.value-reading F x z))

    step-relocate : (F G x t : S) → ⟨ x ∈ˢ B ⟩♯
      → ⟨ Domain F x ⟩♯ → ⟨ Domain G x ⟩♯ → ⟨ Compatible F G x ⟩♯
      → ⟨ Step F x t ⟩♯ → ⟨ Step G x t ⟩♯
    step-relocate F G x t hx domainF domainG agrees =
      map¬¬ (λ { (C , range , rest) → C ,
        subst ⟨_⟩♯ (Ranges.range-step-reading G x C)
          (Operator.relocate (RangeValues.operator B) F G x C hx domainF domainG agrees
            (subst ⟨_⟩♯ (sym (Ranges.range-step-reading F x C)) range)) , rest })

    step-functional : (F x s t : S) → ⟨ x ∈ˢ B ⟩♯ → ⟨ Domain F x ⟩♯
      → ⟨ Step F x s ⟩♯ → ⟨ Step F x t ⟩♯ → s ≡ t
    step-functional F x s t hx domain left right = rec≡ reflect realize
      (λ { (C , rangeC , restC) → rec≡ reflect realize
        (λ { (D , rangeD , restD) → rec≡ reflect realize
          (λ { (H , joinedH , nextS) → rec≡ reflect realize
            (λ { (K , joinedK , nextT) → finish C rangeC D rangeD H joinedH K joinedK nextS nextT }) restD }) restC }) right }) left
      where
      finish : (C : S) → ⟨ Ranges.RangeStep F x C ⟩♯
        → (D : S) → ⟨ Ranges.RangeStep F x D ⟩♯
        → (H : S) → ⟨ Joined C H ⟩♯ → (K : S) → ⟨ Joined D K ⟩♯
        → ⟨ Decisions.Next H x s ⟩♯ → ⟨ Decisions.Next K x t ⟩♯ → s ≡ t
      finish C rangeC D rangeD H joinedH K joinedK nextS nextT =
        Decisions.next-unique H (x , hx) s t nextS
          (subst (λ A → ⟨ Decisions.Next A x t ⟩♯) (sym sameH) nextT)
        where
        sameC : C ≡ D
        sameC = reflect C D
          (Operator.functional (RangeValues.operator B) F x C D hx domain
            (subst ⟨_⟩♯ (sym (Ranges.range-step-reading F x C)) rangeC)
            (subst ⟨_⟩♯ (sym (Ranges.range-step-reading F x D)) rangeD))

        sameH : H ≡ K
        sameH = joined-equality C H joinedH ∙ cong (Chains.join seed) sameC ∙ sym (joined-equality D K joinedK)

    operator : Operator B stepFormula
    operator = record
      { total = λ F x hx domain → map¬¬ (λ { (t , good) → t ,
          subst ⟨_⟩♯ (sym (step-reading F x t)) good }) (step-total F x hx)
      ; relocate = λ F G x t hx domainF domainG agrees good → subst ⟨_⟩♯ (sym (step-reading G x t))
          (step-relocate F G x t hx domainF domainG agrees (subst ⟨_⟩♯ (step-reading F x t) good))
      ; functional = λ F x s t hx domain left right → realize s t
          (step-functional F x s t hx domain
            (subst ⟨_⟩♯ (step-reading F x s) left) (subst ⟨_⟩♯ (step-reading F x t) right))
      }

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
