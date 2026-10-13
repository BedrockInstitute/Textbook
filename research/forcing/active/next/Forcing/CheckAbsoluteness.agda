{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CheckAbsoluteness {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; Term; con; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∀̇∈; ∃̇∈ )
open import FOL.LevyHierarchy using ( Δ₀; δ-∈; δ-≐; δ-∧; δ-∨; δ-⇒; δ-⊥; δ-∀∈; δ-∃∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce; MemForce )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.EntryInduction 𝒮 using ( MembershipInduction )
open import Forcing.Collection 𝒮 using ( HasCollection )
import Forcing.CheckForcing
import Forcing.AtomicEquivalence
import Forcing.FormulaRegularity
import Forcing.ConditionOrder
import Forcing.CheckBounded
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

  module Checks = Forcing.CheckForcing.WithOperations 𝒮 reflect realize extensional pairing separate unite power induction collect describes using ( check; check-name; checked; module AtOrder )
  private module Equivalence = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  private module Regularities = Forcing.FormulaRegularity.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  private module Bounded = Forcing.CheckBounded.WithOperations 𝒮 reflect realize extensional pairing separate unite power induction collect describes using ( module AtOrder )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) (b : S) (hb : ⟨ b ∈ˢ B ⟩♯) where

    private module Atomic = Equivalence.AtOrder B R z order using ( reflexive )
    private module Checked = Checks.AtOrder B R z order using ( equality-reflects; membership-forces; membership-reflects )
    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( below-refl; below-trans )
    private module Regularity = Regularities.AtOrder B R z order using ( module WithConstants )

    private
      map-lookup : ∀ {n} (f : S → S) (γ : Vec S n) (i : Fin n)
        → lookup i (map f γ) ≡ f (lookup i γ)
      map-lookup f [] ()
      map-lookup f (x ∷ γ) zero = refl
      map-lookup f (x ∷ γ) (suc i) = map-lookup f γ i

    names : ∀ {n} → Vec S n → Vec S n
    names = map (Checks.check b)

    names-lookup : ∀ {n} (γ : Vec S n) (i : Fin n)
      → lookup i (names γ) ≡ Checks.check b (lookup i γ)
    names-lookup = map-lookup (Checks.check b)

    named : ∀ {n} (γ : Vec S n) (i : Fin n) → ⟨ Name B (lookup i (names γ)) ⟩♯
    named γ i = subst (λ t → ⟨ Name B t ⟩♯) (sym (names-lookup γ i))
      (Checks.check-name B b (lookup i γ) hb)

    module WithConstants {κ} (K : Type κ) (ι : K → S) where

      private module Ground = At K ι using ( _⊨_; ⟦_⟧ )
      private module Target = At K (λ c → Checks.check b (ι c)) using ( ⟦_⟧ )
      private module Bounds = Bounded.AtOrder.WithConstants B R z order K (λ c → Checks.check b (ι c)) (λ c → Checks.check-name B b (ι c) hb) using ( module AtTerm; module Inference )
      private module Formulas = Regularity.WithConstants K (λ c → Checks.check b (ι c)) (λ c → Checks.check-name B b (ι c) hb) using ( regular )
      module Inference = Bounds.Inference using ( disjunction-density; disjunction-from-density; existential-density; implication-elim; implication-intro; module Compiled )
      module Compiled = Inference.Compiled using ( Forces; eq-reading; mem-reading )
      open Compiled using ( Forces )

      private
        map-term : (f : S → S) → ∀ {n} (t : Term K n) (γ : Vec S n)
          → At.⟦_⟧ K (λ c → f (ι c)) t (map f γ) ≡ f (Ground.⟦ t ⟧ γ)
        map-term f (con c) γ = refl
        map-term f (var i) γ = map-lookup f γ i

      term-reading : ∀ {n} (t : Term K n) (γ : Vec S n)
        → Target.⟦ t ⟧ (names γ) ≡ Checks.check b (Ground.⟦ t ⟧ γ)
      term-reading = map-term (Checks.check b)

      private
        membership-reading : ∀ {n} (t u : Term K n) (γ : Vec S n) (p : S)
          → ⟨ Below B R z p b ⟩♯ → Forces (t ∈̇ u) (names γ) p ≡ Ground._⊨_ γ (t ∈̇ u)
        membership-reading t u γ p hp = Compiled.mem-reading t u (names γ) p
          ∙ cong₂ (MemForce B R z p) (term-reading t γ) (term-reading u γ)
          ∙ Ω♯≡
            (Checked.membership-reflects b hb (Ground.⟦ t ⟧ γ) (Ground.⟦ u ⟧ γ)
              (Checks.check b (Ground.⟦ t ⟧ γ)) (Checks.check b (Ground.⟦ u ⟧ γ)) p
              (Checks.checked b (Ground.⟦ t ⟧ γ)) (Checks.checked b (Ground.⟦ u ⟧ γ)) hp)
            (Checked.membership-forces b hb (Ground.⟦ t ⟧ γ) (Ground.⟦ u ⟧ γ)
              (Checks.check b (Ground.⟦ t ⟧ γ)) (Checks.check b (Ground.⟦ u ⟧ γ)) p
              (Checks.checked b (Ground.⟦ t ⟧ γ)) (Checks.checked b (Ground.⟦ u ⟧ γ)) (fst hp) (snd (snd hp)))

        equality-reading : ∀ {n} (t u : Term K n) (γ : Vec S n) (p : S)
          → ⟨ Below B R z p b ⟩♯ → Forces (t ≐ u) (names γ) p ≡ Ground._⊨_ γ (t ≐ u)
        equality-reading t u γ p hp = Compiled.eq-reading t u (names γ) p
          ∙ cong₂ (EqForce B R z p) (term-reading t γ) (term-reading u γ)
          ∙ Ω♯≡
            (λ equal → realize (Ground.⟦ t ⟧ γ) (Ground.⟦ u ⟧ γ)
              (Checked.equality-reflects b hb (Ground.⟦ t ⟧ γ) (Ground.⟦ u ⟧ γ)
                (Checks.check b (Ground.⟦ t ⟧ γ)) (Checks.check b (Ground.⟦ u ⟧ γ)) p
                (Checks.checked b (Ground.⟦ t ⟧ γ)) (Checks.checked b (Ground.⟦ u ⟧ γ)) hp equal))
            (λ equal → subst (λ y → ⟨ EqForce B R z p (Checks.check b (Ground.⟦ t ⟧ γ)) (Checks.check b y) ⟩♯)
              (reflect (Ground.⟦ t ⟧ γ) (Ground.⟦ u ⟧ γ) equal)
              (Atomic.reflexive p (Checks.check b (Ground.⟦ t ⟧ γ)) (fst hp)
                (Checks.check-name B b (Ground.⟦ t ⟧ γ) hb)))

      opaque
       unfolding Forces
       agreement : ∀ {n} (φ : Formula K n) → Δ₀ φ → (γ : Vec S n) (p : S)
         → ⟨ Below B R z p b ⟩♯ → Forces φ (names γ) p ≡ Ground._⊨_ γ φ
       agreement (t ∈̇ u) δ-∈ γ p hp = membership-reading t u γ p hp
       agreement (t ≐ u) δ-≐ γ p hp = equality-reading t u γ p hp
       agreement (φ ∧̇ ψ) (δ-∧ left right) γ p hp = cong₂ _∧̃_
         (agreement φ left γ p hp) (agreement ψ right γ p hp)
       agreement (φ ∨̇ ψ) (δ-∨ left right) γ p hp = Ω♯≡ forward backward
         where
         forward : ⟨ Forces (φ ∨̇ ψ) (names γ) p ⟩♯ → ⟨ Ground._⊨_ γ (φ ∨̇ ψ) ⟩♯
         forward forced = rec¬¬ (Ground._⊨_ γ (φ ∨̇ ψ))
           (λ { (q , hq , choices) → map¬¬
             (λ { (inl h) → inl (subst ⟨_⟩♯ (agreement φ left γ q (Conditions.below-trans b p q hb hq hp)) h)
                ; (inr h) → inr (subst ⟨_⟩♯ (agreement ψ right γ q (Conditions.below-trans b p q hb hq hp)) h) }) choices })
           (Inference.disjunction-density φ ψ (names γ) p forced p
             (Conditions.below-refl p (fst hp) (fst (snd hp))))

         backward : ⟨ Ground._⊨_ γ (φ ∨̇ ψ) ⟩♯ → ⟨ Forces (φ ∨̇ ψ) (names γ) p ⟩♯
         backward choice = Inference.disjunction-from-density φ ψ (names γ) p
           (λ q hq → ∣ q , Conditions.below-refl q (fst hq) (fst (snd hq)) , map¬¬
             (λ { (inl h) → inl (subst ⟨_⟩♯ (sym (agreement φ left γ q (Conditions.below-trans b p q hb hq hp))) h)
                ; (inr h) → inr (subst ⟨_⟩♯ (sym (agreement ψ right γ q (Conditions.below-trans b p q hb hq hp))) h) }) choice ∣¬¬)
       agreement (φ ⇒̇ ψ) (δ-⇒ left right) γ p hp = Ω♯≡
         (λ implication antecedent → subst ⟨_⟩♯ (agreement ψ right γ p hp)
           (Inference.implication-elim φ ψ (names γ)
             p (fst hp , fst (snd hp)) implication
             (subst ⟨_⟩♯ (sym (agreement φ left γ p hp)) antecedent)))
         (λ implication → Inference.implication-intro φ ψ (names γ) p
           (λ q hq antecedent → subst ⟨_⟩♯ (sym (agreement ψ right γ q (Conditions.below-trans b p q hb hq hp)))
             (implication (subst ⟨_⟩♯ (agreement φ left γ q (Conditions.below-trans b p q hb hq hp)) antecedent))))
       agreement ⊥̇ δ-⊥ γ p hp = refl
       agreement (∀̇∈ t φ) (δ-∀∈ bounded) γ p hp =
         Bounds.AtTerm.universal-reading (names γ) (named γ) t b (Ground.⟦ t ⟧ γ) hb (term-reading t γ)
           φ p (fst hp , fst (snd hp)) (snd (snd hp))
         ∙ cong (λ P → ∀̃[ y ∶ S ] (y ∈ˢ Ground.⟦ t ⟧ γ) ⇒̃ P y)
           (funExt (λ y → agreement φ bounded (y ∷ γ) p hp))
       agreement (∃̇∈ t φ) (δ-∃∈ bounded) γ p hp = Ω♯≡ forward backward
         where
         module Reading = Bounds.AtTerm (names γ) (named γ) t b (Ground.⟦ t ⟧ γ) hb (term-reading t γ) using ( existential-density; existential-from-density )

         forward : ⟨ Forces (∃̇∈ t φ) (names γ) p ⟩♯ → ⟨ Ground._⊨_ γ (∃̇∈ t φ) ⟩♯
         forward forced = rec¬¬ (Ground._⊨_ γ (∃̇∈ t φ))
           (λ { (q , hq , found) → map¬¬ (λ { (y , hy , body) → y , hy ,
             subst ⟨_⟩♯ (agreement φ bounded (y ∷ γ) q (Conditions.below-trans b p q hb hq hp)) body }) found })
           (Reading.existential-density φ p forced p (Conditions.below-refl p (fst hp) (fst (snd hp))))

         backward : ⟨ Ground._⊨_ γ (∃̇∈ t φ) ⟩♯ → ⟨ Forces (∃̇∈ t φ) (names γ) p ⟩♯
         backward found = Reading.existential-from-density φ p (fst hp , fst (snd hp)) (snd (snd hp))
           (λ q hq → ∣ q , Conditions.below-refl q (fst hq) (fst (snd hq)) , map¬¬
             (λ { (y , hy , body) → y , hy , subst ⟨_⟩♯
               (sym (agreement φ bounded (y ∷ γ) q (Conditions.below-trans b p q hb hq hp))) body }) found ∣¬¬)
