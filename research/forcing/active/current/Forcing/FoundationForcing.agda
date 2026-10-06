{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.FoundationForcing {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; unary; unary-reading )
open import Forcing.Names 𝒮 using ( Name; Support; nameAt )
open import Forcing.AtomicSyntax 𝒮 using ( Below; belowAt; MemForce; memForceAt )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.EntryInduction 𝒮 using ( MembershipInduction )
open import Forcing.AxiomSyntax using ( minimumAt; foundationSentence )
import Forcing.Names
import Forcing.ConditionOrder
import Forcing.EntryInduction
import Forcing.AtomicEquivalence
import Forcing.AtomicRegularity
import Forcing.FormulaInference

open hPropView 𝒮
open At S id using ( _⊨_ )

MinName : (B R z p a t : S) → hProp ℓ
MinName B R z p a t = Name B a ⊓ (MemForce B R z p a t
  ⊓ (∀[ s ∶ S ] ∀[ b ∶ S ] Entry s b a
    ⇒ (∀[ q ∶ S ] Below B R z q p ⇒ (MemForce B R z q s t ⇒ ⊥ {ℓ}))))

minNameAt : ∀ {n} → (B R z p a t : Fin n) → Formula S n
minNameAt B R z p a t = nameAt B a ∧̇ (memForceAt B R z p a t
  ∧̇ (∀̇ (∀̇ (entryAt (suc zero) zero (suc (suc a))
    ⇒̇ (∀̇ (belowAt (suc (suc (suc B))) (suc (suc (suc R))) (suc (suc (suc z)))
      zero (suc (suc (suc p))) ⇒̇ (memForceAt (suc (suc (suc B))) (suc (suc (suc R)))
        (suc (suc (suc z))) zero (suc (suc zero)) (suc (suc (suc t))) ⇒̇ ⊥̇)))))))

Possible : (B R z q a t : S) → hProp ℓ
Possible B R z q a t = ∃[ r ∶ S ] Below B R z r q ⊓ MemForce B R z r a t

possibleAt : ∀ {n} → (B R z q a t : Fin n) → Formula S n
possibleAt B R z q a t = ∃̇ (belowAt (suc B) (suc R) (suc z) zero (suc q)
  ∧̇ memForceAt (suc B) (suc R) (suc z) zero (suc a) (suc t))

private
  i₀ i₁ i₂ i₃ i₄ i₅ : Fin 6
  i₀ = zero
  i₁ = suc zero
  i₂ = suc (suc zero)
  i₃ = suc (suc (suc zero))
  i₄ = suc (suc (suc (suc zero)))
  i₅ = suc (suc (suc (suc (suc zero))))

minimumFormula : (B R z t : S) → Formula S 1
minimumFormula B R z t = unary (∃̇ minNameAt i₅ i₄ i₃ i₁ i₀ i₂) (t ∷ z ∷ R ∷ B ∷ [])

minimum-reading : (B R z t p : S)
  → ((p ∷ []) ⊨ minimumFormula B R z t) ≡ (∃[ a ∶ S ] MinName B R z p a t)
minimum-reading B R z t p = unary-reading (∃̇ minNameAt i₅ i₄ i₃ i₁ i₀ i₂)
  (t ∷ z ∷ R ∷ B ∷ []) p

possibleFormula : (B R z q t : S) → Formula S 1
possibleFormula B R z q t = unary (possibleAt i₅ i₄ i₃ i₂ i₀ i₁) (t ∷ q ∷ z ∷ R ∷ B ∷ [])

possible-reading : (B R z q t a : S)
  → ((a ∷ []) ⊨ possibleFormula B R z q t) ≡ Possible B R z q a t
possible-reading B R z q t a = unary-reading (possibleAt i₅ i₄ i₃ i₂ i₀ i₁)
  (t ∷ q ∷ z ∷ R ∷ B ∷ []) a

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
  (induction : MembershipInduction) where

  private module Names = Forcing.Names.WithEquality 𝒮 reflect realize using ( name-entry; support-entry )
  private module Induction = Forcing.EntryInduction.WithInduction 𝒮 induction using ( entry-minimum )
  private module Equivalence = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )

  module AtOrder (lem : LEM ℓ) (B R z : S) (order : ConditionOrder B R z) where

    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; below-refl; below-trans )
    private module Atomic = Equivalence.AtOrder B R z order using ( membership-entry; membership-left )
    private module Regularity = Forcing.AtomicRegularity.AtOrder 𝒮 B R z order using ( membership-lower )
    module Inference = Forcing.FormulaInference.AtOrder.WithConstants 𝒮 B R z order ⊥₀ ⊥₀-rec using ( Witnesses; existential-density; existential-from-density; implication-elim; implication-intro; module Clauses; module Compiled )
    module Compiled = Inference.Compiled
    open Compiled using ( Forces )

    Minima : S → S → hProp ℓ
    Minima t p = ∃[ a ∶ S ] MinName B R z p a t

    abstract
      minimum-density : (t A : S) → ⟨ Support B A ⟩ → ⟨ t ∈ˢ A ⟩
        → (s b : S) → ⟨ Entry s b t ⟩ → ⟨ b ∈ˢ B ⟩
        → ⟨ Conditions.Dense (Minima t) b ⟩
      minimum-density t A supported htA s b entry hb q hq = rec₁ target-isProp
        (λ { (a , haD , minimum) →
          let decoded = subst ⟨_⟩ (reading a) haD
              haA = fst decoded
          in rec₁ target-isProp
          (λ { (r , hrq , ham) → ∣ r , hrq , ∣ a , ∣ A , haA , supported ∣₁ , ham ,
            (λ c d hcd v hvr hcm → minimum c d hcd
              (subst ⟨_⟩ (sym (reading c))
                (fst (Names.support-entry B A a c d supported haA hcd) ,
                ∣ v , Conditions.below-trans q r v (fst hq) hvr hrq , hcm ∣₁))) ∣₁ ∣₁ }) (snd decoded) })
        (Induction.entry-minimum lem D ∣ s , subst ⟨_⟩ (sym (reading s))
          (fst (Names.support-entry B A t s b supported htA entry) ,
          ∣ q , Conditions.below-refl q (fst hq) (fst (snd hq)) ,
            Atomic.membership-entry q s t b (fst hq)
              ∣ A , fst (Names.support-entry B A t s b supported htA entry) , supported ∣₁ hb
              entry (snd (snd hq)) ∣₁) ∣₁)
        where
        D : S
        D = ℩ (separate A (possibleFormula B R z q t))
        reading : (a : S) → (a ∈ˢ D) ≡ ((a ∈ˢ A) ⊓ Possible B R z q a t)
        reading a = ℩-spec (separate A (possibleFormula B R z q t)) a
          ∙ cong ((a ∈ˢ A) ⊓_) (possible-reading B R z q t a)
        target-isProp : isProp ⟨ ∃[ r ∶ S ] Below B R z r q ⊓ Minima t r ⟩
        target-isProp = ⟨ ∃[ r ∶ S ] Below B R z r q ⊓ Minima t r ⟩isProp

      member-minimum-density : (t s p : S) → ⟨ Name B t ⟩ → ⟨ MemForce B R z p s t ⟩
        → ⟨ Conditions.Dense (Minima t) p ⟩
      member-minimum-density t s p ht member q hq = rec₁ target-isProp
        (λ { (A , htA , supported) → rec₁ target-isProp
          (λ { (r , children) → rec₁ target-isProp
            (λ { (a , weights) → rec₁ target-isProp
              (λ { (b , hrq , entry , hrb , equal) → map₁
                (λ { (v , hvr , minimum) → v , Conditions.below-trans q r v (fst hq) hvr hrq , minimum })
                (minimum-density t A supported htA a b entry
                  (snd (Names.support-entry B A t a b supported htA entry))
                  r (fst hrq , fst (snd hrq) , hrb)) }) weights }) children }) (snd member q hq) }) ht
        where
        target-isProp : isProp ⟨ ∃[ r ∶ S ] Below B R z r q ⊓ Minima t r ⟩
        target-isProp = ⟨ ∃[ r ∶ S ] Below B R z r q ⊓ Minima t r ⟩isProp

    private
      memberBody : Formula ⊥₀ 2
      memberBody = var zero ∈̇ var (suc zero)

      minimumBody : Formula ⊥₀ 2
      minimumBody = minimumAt (suc zero) zero

      inTarget inMinimum : Formula ⊥₀ 3
      inTarget = var zero ∈̇ var (suc (suc zero))
      inMinimum = var zero ∈̇ var (suc zero)

      disjointBody : Formula ⊥₀ 3
      disjointBody = inTarget ⇒̇ (inMinimum ⇒̇ ⊥̇)

      reject-common : (p a t y q : S) → ⟨ Name B a ⟩ → ⟨ Name B t ⟩ → ⟨ Name B y ⟩
        → ⟨ MinName B R z p a t ⟩ → ⟨ Below B R z q p ⟩
        → ⟨ MemForce B R z q y t ⟩ → ⟨ MemForce B R z q y a ⟩ → ⟨ ⊥ {ℓ} ⟩
      reject-common p a t y q ha ht hy minimum hqp hyt hya = rec₁ ⟨ ⊥ {ℓ} ⟩isProp
        (λ { (r , children) → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
          (λ { (c , weights) → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
            (λ { (b , hrq , entry , hrb , equal) → snd (snd minimum) c b entry r
              (Conditions.below-trans p q r (fst (fst (snd minimum))) hrq hqp)
              (Atomic.membership-left r y c t hy (fst (Names.name-entry B a c b ha entry)) ht equal
                (Regularity.membership-lower y t q r (fst hyt) hrq hyt)) }) weights }) children })
        (snd hya q (Conditions.below-refl q (fst hqp) (fst (snd hqp))))

    abstract
      opaque
       unfolding Forces
       minimum-forces : (p a t : S) → ⟨ Positive B z p ⟩ → ⟨ Name B t ⟩
         → ⟨ MinName B R z p a t ⟩ → ⟨ Forces minimumBody (a ∷ t ∷ []) p ⟩
       minimum-forces p a t positive ht minimum =
         subst ⟨_⟩ (sym (Compiled.mem-reading (var zero) (var (suc zero)) (a ∷ t ∷ []) p))
           (fst (snd minimum)) ,
         subst ⟨_⟩ (sym (Inference.Clauses.universal-reading disjointBody (a ∷ t ∷ []) p))
           (λ y hy → Inference.implication-intro inTarget (inMinimum ⇒̇ ⊥̇) (y ∷ a ∷ t ∷ []) p
             (λ q hqp forcedTarget → Inference.implication-intro inMinimum ⊥̇ (y ∷ a ∷ t ∷ []) q
               (λ r hrq forcedMinimum → reject-common p a t y r (fst minimum) ht hy minimum
                 (Conditions.below-trans p q r (fst positive) hrq hqp)
                 (Regularity.membership-lower y t q r (fst hqp) hrq
                   (subst ⟨_⟩ (Compiled.mem-reading (var zero) (var (suc (suc zero))) (y ∷ a ∷ t ∷ []) q)
                     forcedTarget))
                 (subst ⟨_⟩ (Compiled.mem-reading (var zero) (var (suc zero)) (y ∷ a ∷ t ∷ []) r)
                   forcedMinimum))))

      foundation-witness-density : (t p : S) → ⟨ Name B t ⟩
        → ⟨ Forces (∃̇ memberBody) (t ∷ []) p ⟩
        → ⟨ Conditions.Dense (Inference.Witnesses minimumBody (t ∷ [])) p ⟩
      foundation-witness-density t p ht nonempty q hq = rec₁ target-isProp
        (λ { (r , hrq , witnesses) → rec₁ target-isProp
          (λ { (s , hs , forced) → map₁
            (λ { (v , hvr , minima) → v , Conditions.below-trans q r v (fst hq) hvr hrq ,
              map₁ (λ { (a , minimum) → a , fst minimum ,
                minimum-forces v a t (fst hvr , fst (snd hvr)) ht minimum }) minima })
            (member-minimum-density t s r ht
              (subst ⟨_⟩ (Compiled.mem-reading (var zero) (var (suc zero)) (s ∷ t ∷ []) r) forced)
              r (Conditions.below-refl r (fst hrq) (fst (snd hrq)))) }) witnesses })
        (Inference.existential-density lem memberBody (t ∷ []) p nonempty q hq)
        where
        target-isProp : isProp ⟨ ∃[ r ∶ S ] Below B R z r q
          ⊓ Inference.Witnesses minimumBody (t ∷ []) r ⟩
        target-isProp = ⟨ ∃[ r ∶ S ] Below B R z r q
          ⊓ Inference.Witnesses minimumBody (t ∷ []) r ⟩isProp

      foundation-forcing : (p : S) → ⟨ Positive B z p ⟩ → ⟨ Forces foundationSentence [] p ⟩
      foundation-forcing p positive = subst ⟨_⟩
        (sym (Inference.Clauses.universal-reading ((∃̇ memberBody) ⇒̇ ∃̇ minimumBody) [] p))
        (λ t ht → Inference.implication-intro (∃̇ memberBody) (∃̇ minimumBody) (t ∷ []) p
          (λ q hq nonempty → Inference.existential-from-density minimumBody (t ∷ []) q
            (foundation-witness-density t q ht nonempty)))
