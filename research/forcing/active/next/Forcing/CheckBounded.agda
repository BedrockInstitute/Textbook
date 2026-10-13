{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CheckBounded {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; Term; con; var; _∈̇_; _∧̇_; _⇒̇_; ∀̇∈; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce; MemForce; Below )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.EntryInduction 𝒮 using ( MembershipInduction )
open import Forcing.Collection 𝒮 using ( HasCollection )
import Forcing.CheckMembership
import Forcing.AtomicEquivalence
import Forcing.FormulaRegularity
import Forcing.FormulaTransport
import Forcing.ConditionOrder
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (extensional : {s t : S} → ((p : S) → (p ∈ˢ s) ≡ (p ∈ˢ t)) → s ≡ t)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
  (induction : MembershipInduction) (collect : HasCollection) (describes : DefinableDescription) where

  private module Members = Forcing.CheckMembership.WithOperations 𝒮 reflect realize extensional pairing separate unite power induction collect describes using ( module AtOrder; module Checks )
  private module Equivalence = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  private module Regularities = Forcing.FormulaRegularity.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  private module Transports = Forcing.FormulaTransport.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  module Checks = Members.Checks using ( check; check-name; checked )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Core = Members.AtOrder B R z order using ( member-density; witness-member )
    private module Atomic = Equivalence.AtOrder B R z order using ( reflexive )
    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; below-refl; below-trans )
    private module Regularity = Regularities.AtOrder B R z order using ( module Logic; module WithConstants )
    open Regularity.Logic using ( Regular )

    module WithConstants {κ} (K : Type κ) (ι : K → S)
      (constants : (c : K) → ⟨ Name B (ι c) ⟩♯) where

      private module Formulas = Regularity.WithConstants K ι constants using ( Named; regular )
      private module Transport = Transports.AtOrder.WithConstants B R z order K ι constants using ( Equated; along; module Inference )
      module Inference = Transport.Inference using ( disjunction-density; disjunction-from-density; existential-density; existential-from-density; implication-elim; implication-intro; module Compiled )
      module Compiled = Inference.Compiled
      open Compiled using ( Forces )
      open Formulas using ( Named )

      private module Source = At K ι using ( ⟦_⟧ )

      private
        weaken-reading : ∀ {n} (t : Term K n) (a : S) (γ : Vec S n)
          → Source.⟦ Compiled.weaken t ⟧ (a ∷ γ) ≡ Source.⟦ t ⟧ γ
        weaken-reading (con c) a γ = refl
        weaken-reading (var i) a γ = refl

      module AtTerm {n} (γ : Vec S n) (named : Named γ) (t : Term K n) (b x : S)
        (hb : ⟨ b ∈ˢ B ⟩♯) (atX : Source.⟦ t ⟧ γ ≡ Checks.check b x) where

        private
          memberFormula : Formula K (suc n)
          memberFormula = var zero ∈̇ Compiled.weaken t

          named-head : (a : S) → ⟨ Name B a ⟩♯ → Named (a ∷ γ)
          named-head a ha zero = ha
          named-head a ha (suc i) = named i

          member-reading : (a p : S) → Forces memberFormula (a ∷ γ) p
            ≡ MemForce B R z p a (Checks.check b x)
          member-reading a p = Compiled.mem-reading (var zero) (Compiled.weaken t) (a ∷ γ) p
            ∙ cong (MemForce B R z p a) (weaken-reading t a γ ∙ atX)

          head-agreement : (φ : Formula K (suc n)) (a y p : S)
            → ⟨ Name B a ⟩♯ → ⟨ Positive B z p ⟩♯
            → ⟨ EqForce B R z p a (Checks.check b y) ⟩♯
            → Forces φ (a ∷ γ) p ≡ Forces φ (Checks.check b y ∷ γ) p
          head-agreement φ a y p ha positive equal = Transport.along φ (a ∷ γ)
            (Checks.check b y ∷ γ) (named-head a ha)
            (named-head (Checks.check b y) (Checks.check-name B b y hb)) p positive equated
            where
            equated : Transport.Equated p (a ∷ γ) (Checks.check b y ∷ γ)
            equated zero = equal
            equated (suc i) = Atomic.reflexive p (lookup i γ) (fst positive) (named i)

          checked-member : (y p : S) → ⟨ y ∈ˢ x ⟩♯ → ⟨ p ∈ˢ B ⟩♯ → ⟨ Entry p b R ⟩♯
            → ⟨ Forces memberFormula (Checks.check b y ∷ γ) p ⟩♯
          checked-member y p hy hp hpb = subst ⟨_⟩♯ (sym (member-reading (Checks.check b y) p))
            (Core.witness-member b x (Checks.check b y) p hb hp hpb (Checks.check-name B b y hb)
              ∣ y , hy , Atomic.reflexive p (Checks.check b y) hp (Checks.check-name B b y hb) ∣¬¬)

        AllChecked : Formula K (suc n) → S → Ω♯ (ℓ-suc ℓ)
        AllChecked φ p = ∀̃[ y ∶ S ] (y ∈ˢ x) ⇒̃ Forces φ (Checks.check b y ∷ γ) p

        opaque
         unfolding Forces
         universal-in : (φ : Formula K (suc n)) (p : S) → ⟨ Positive B z p ⟩♯
           → ⟨ AllChecked φ p ⟩♯ → ⟨ Forces (∀̇∈ t φ) γ p ⟩♯
         universal-in φ p positive all = subst ⟨_⟩♯
           (sym (Inference.Compiled.universal-reading (memberFormula ⇒̇ φ) γ p))
           (λ a ha → Inference.implication-intro memberFormula φ (a ∷ γ) p
             (λ q hq member → Regular.closed (Formulas.regular φ (a ∷ γ) (named-head a ha)) q
               (fst hq , fst (snd hq)) (λ r hr → rec¬¬ (target a r)
                 (λ { (s , hs , found) → map¬¬ (λ { (y , hy , equal) → s , hs ,
                   subst ⟨_⟩♯ (sym (head-agreement φ a y s ha (fst hs , fst (snd hs)) equal))
                     (Regular.lower (Formulas.regular φ (Checks.check b y ∷ γ)
                       (named-head (Checks.check b y) (Checks.check-name B b y hb))) p s (fst positive)
                       (Conditions.below-trans p q s (fst positive)
                         (Conditions.below-trans q r s (fst hq) hs hr) hq) (all y hy)) }) found })
                 (Core.member-density b x a q (subst ⟨_⟩♯ (member-reading a q) member) r hr))))
           where
           target : S → S → Ω♯ (ℓ-suc ℓ)
           target a r = ∃̄[ s ∶ S ] Below B R z s r ∧̃ Forces φ (a ∷ γ) s

        opaque
         unfolding Forces
         universal-out : (φ : Formula K (suc n)) (p : S)
           → ⟨ Positive B z p ⟩♯ → ⟨ Entry p b R ⟩♯
           → ⟨ Forces (∀̇∈ t φ) γ p ⟩♯ → ⟨ AllChecked φ p ⟩♯
         universal-out φ p positive hpb all y hy = Inference.implication-elim
           memberFormula φ (Checks.check b y ∷ γ) p positive
           (subst ⟨_⟩♯ (Inference.Compiled.universal-reading (memberFormula ⇒̇ φ) γ p) all
             (Checks.check b y) (Checks.check-name B b y hb))
           (checked-member y p hy (fst positive) hpb)

        abstract
          universal-reading : (φ : Formula K (suc n)) (p : S)
            → ⟨ Positive B z p ⟩♯ → ⟨ Entry p b R ⟩♯
            → Forces (∀̇∈ t φ) γ p ≡ AllChecked φ p
          universal-reading φ p positive hpb = Ω♯≡
            (universal-out φ p positive hpb) (universal-in φ p positive)

        SomeChecked : Formula K (suc n) → S → Ω♯ (ℓ-suc ℓ)
        SomeChecked φ p = ∃̄[ y ∶ S ] (y ∈ˢ x) ∧̃ Forces φ (Checks.check b y ∷ γ) p

        opaque
         unfolding Forces
         existential-density : (φ : Formula K (suc n)) (p : S)
           → ⟨ Forces (∃̇∈ t φ) γ p ⟩♯ → ⟨ Conditions.Dense (SomeChecked φ) p ⟩♯
         existential-density φ p forced q hq = rec¬¬ target
           (λ { (r , hr , names) → rec¬¬ target (at-name r hr) names })
           (Inference.existential-density (memberFormula ∧̇ φ) γ p forced q hq)
           where
           target : Ω♯ (ℓ-suc ℓ)
           target = ∃̄[ r ∶ S ] Below B R z r q ∧̃ SomeChecked φ r

           opaque
            unfolding Forces
            at-name : (r : S) → ⟨ Below B R z r q ⟩♯
              → Σ[ a ∶ S ] ⟨ Name B a ∧̃ Forces (memberFormula ∧̇ φ) (a ∷ γ) r ⟩♯
              → ⟨ target ⟩♯
            at-name r hr (a , ha , member , body) = map¬¬
              (λ { (s , hs , found) → s , Conditions.below-trans q r s (fst hq) hs hr ,
                map¬¬ (λ { (y , hy , equal) → y , hy ,
                  subst ⟨_⟩♯ (head-agreement φ a y s ha (fst hs , fst (snd hs)) equal)
                    (Regular.lower (Formulas.regular φ (a ∷ γ) (named-head a ha)) r s
                      (fst hr) hs body) }) found })
              (Core.member-density b x a r (subst ⟨_⟩♯ (member-reading a r) member) r
                (Conditions.below-refl r (fst hr) (fst (snd hr))))

        opaque
         unfolding Forces
         existential-from-density : (φ : Formula K (suc n)) (p : S)
           → ⟨ Positive B z p ⟩♯ → ⟨ Entry p b R ⟩♯
           → ⟨ Conditions.Dense (SomeChecked φ) p ⟩♯ → ⟨ Forces (∃̇∈ t φ) γ p ⟩♯
         existential-from-density φ p positive hpb dense =
           Inference.existential-from-density (memberFormula ∧̇ φ) γ p
             (λ q hq → map¬¬ (λ { (r , hr , found) → r , hr , map¬¬
               (λ { (y , hy , body) → Checks.check b y , Checks.check-name B b y hb ,
                 checked-member y r hy (fst hr)
                   (ConditionOrder.transitive order r p b (fst hr) (fst positive) hb
                     (snd (snd (Conditions.below-trans p q r (fst positive) hr hq))) hpb) , body }) found })
               (dense q hq))

        abstract
          existential-reading : (φ : Formula K (suc n)) (p : S)
            → ⟨ Positive B z p ⟩♯ → ⟨ Entry p b R ⟩♯
            → Forces (∃̇∈ t φ) γ p ≡ Conditions.Dense (SomeChecked φ) p
          existential-reading φ p positive hpb = Ω♯≡
            (existential-density φ p) (existential-from-density φ p positive hpb)
