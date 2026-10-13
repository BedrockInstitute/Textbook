{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.NameChoices {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; _∧̇_; ∃̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; binary; binary-reading )
open import Forcing.Names 𝒮 using ( Name; Support )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce; MemForce )
open import Forcing.NameSeparations 𝒮 using ( Source; sourceAt )
open import Forcing.MinSelection 𝒮 using ( MinMember; minMemberAt )
open import Forcing.WellOrder 𝒮 using ( WellOrder )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
import Forcing.MinSelection
import Forcing.ConditionOrder
import Forcing.AtomicEquivalence
import Forcing.NameConstruction
import Forcing.Names

open import Forcing.Extraction 𝒮 using ( rec≡ )
open import Forcing.Stable using ( _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Selection : (B R z A W τ s p : S) → Ω♯ (ℓ-suc ℓ)
Selection B R z A W τ s p = ∃̄[ t ∶ S ] Source B R z τ t p ∧̃ MinMember B R z A W p s t

private
  i₀ i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈ : Fin 9
  i₀ = zero
  i₁ = suc zero
  i₂ = suc (suc zero)
  i₃ = suc (suc (suc zero))
  i₄ = suc (suc (suc (suc zero)))
  i₅ = suc (suc (suc (suc (suc zero))))
  i₆ = suc (suc (suc (suc (suc (suc zero)))))
  i₇ = suc (suc (suc (suc (suc (suc (suc zero))))))
  i₈ = suc (suc (suc (suc (suc (suc (suc (suc zero)))))))

selectionFormula : (B R z A W τ : S) → Formula S 2
selectionFormula B R z A W τ = binary
  (∃̇ (sourceAt i₈ i₇ i₆ i₃ i₀ i₁ ∧̇ minMemberAt i₈ i₇ i₆ i₅ i₄ i₁ i₂ i₀))
  (τ ∷ W ∷ A ∷ z ∷ R ∷ B ∷ [])

selection-reading : (B R z A W τ s p : S)
  → ((p ∷ s ∷ []) ⊨ selectionFormula B R z A W τ) ≡ Selection B R z A W τ s p
selection-reading B R z A W τ s p = binary-reading
  (∃̇ (sourceAt i₈ i₇ i₆ i₃ i₀ i₁ ∧̇ minMemberAt i₈ i₇ i₆ i₅ i₄ i₁ i₂ i₀))
  (τ ∷ W ∷ A ∷ z ∷ R ∷ B ∷ []) p s

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
  where

  private module Construction = Forcing.NameConstruction.WithOperations 𝒮 reflect realize pairing separate unite power using ( comprehend; entry-reading; name-comprehension )
  private module Equality = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  private module Names = Forcing.Names.WithEquality 𝒮 reflect realize using ( name-entry )
  private module Minima = Forcing.MinSelection.WithSeparation 𝒮 separate using ( module AtOrder )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Atomic = Equality.AtOrder B R z order using ( membership-entry; membership-right; symmetric )
    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; below-refl )
    private module Minimum = Minima.AtOrder B R z order using ( minimum-lower )

    abstract
      minimum-unique : (A W : S) → ⟨ WellOrder A W ⟩♯ → (p s t v w : S)
        → ⟨ Positive B z p ⟩♯ → ⟨ Name B s ⟩♯ → ⟨ Name B t ⟩♯ → ⟨ Name B v ⟩♯ → ⟨ Name B w ⟩♯
        → ⟨ MinMember B R z A W p s t ⟩♯ → ⟨ MinMember B R z A W p v w ⟩♯
        → ⟨ EqForce B R z p t w ⟩♯ → s ≡ v
      minimum-unique A W well p s t v w positive hs ht hv hw left right equal =
        rec≡ reflect realize
          (λ { (inl same) → reflect s v same
             ; (inr compared) → rec≡ reflect realize
               (λ { (inl earlier) → ⊥*-rec (snd (snd right) s (fst left) earlier p
                 (Conditions.below-refl p (fst positive) (snd positive))
                 (Atomic.membership-right p s t w hs ht hw equal (fst (snd left))))
                  ; (inr earlier) → ⊥*-rec (snd (snd left) v (fst right) earlier p
                 (Conditions.below-refl p (fst positive) (snd positive))
                 (Atomic.membership-right p v w t hv hw ht (Atomic.symmetric p t w ht hw equal) (fst (snd right)))) }) compared })
          (fst (snd (snd well)) s (fst left) v (fst right))

    module AtSupport (A W τ : S) (supported : ⟨ Support B A ⟩♯) (named-source : ⟨ Name B τ ⟩♯) where

      choiceRoot : S
      choiceRoot = Construction.comprehend A B (selectionFormula B R z A W τ)

      choice-root-name : ⟨ Name B choiceRoot ⟩♯
      choice-root-name = Construction.name-comprehension A B (selectionFormula B R z A W τ) supported

      choice-root-entry : (s p : S) → Entry s p choiceRoot ≡
        ((s ∈ˢ A) ∧̃ ((p ∈ˢ B) ∧̃ Selection B R z A W τ s p))
      choice-root-entry s p = Construction.entry-reading A B (selectionFormula B R z A W τ) s p
        ∙ cong (λ P → (s ∈ˢ A) ∧̃ ((p ∈ˢ B) ∧̃ P)) (selection-reading B R z A W τ s p)

      minimum-member : (p s t : S) → ⟨ Source B R z τ t p ⟩♯ → ⟨ MinMember B R z A W p s t ⟩♯
        → ⟨ MemForce B R z p s choiceRoot ⟩♯
      minimum-member p s t source minimum = Atomic.membership-entry p s choiceRoot p
        (fst (fst (snd minimum))) ∣ A , fst minimum , supported ∣¬¬ (fst (fst (snd minimum)))
        (subst ⟨_⟩♯ (sym (choice-root-entry s p))
          (fst minimum , fst (fst (snd minimum)) , ∣ t , source , minimum ∣¬¬))
        (ConditionOrder.reflexive order p (fst (fst (snd minimum))))

      Witness : (y p : S) → Ω♯ (ℓ-suc ℓ)
      Witness y p = ∃̄[ s ∶ S ] ∃̄[ t ∶ S ] EqForce B R z p y s ∧̃
        (Source B R z τ t p ∧̃ MinMember B R z A W p s t)

      private
        source-lower : (t p q : S) → ⟨ p ∈ˢ B ⟩♯ → ⟨ Below B R z q p ⟩♯
          → ⟨ Source B R z τ t p ⟩♯ → ⟨ Source B R z τ t q ⟩♯
        source-lower t p q hp hq = map¬¬ (λ { (c , entry , below) → c , entry ,
          fst hq , fst (snd hq) , ConditionOrder.transitive order q p c (fst hq) hp
            (snd (Names.name-entry B τ t c named-source entry)) (snd (snd hq)) (snd (snd below)) })

      member-density : (y p : S) → ⟨ MemForce B R z p y choiceRoot ⟩♯
        → ⟨ Conditions.Dense (Witness y) p ⟩♯
      member-density y p member q hq = rec¬¬ target
        (λ { (r , children) → rec¬¬ target
          (λ { (s , weights) → rec¬¬ target
            (λ { (c , hr , entry , hrc , equal) → follow r s c hr entry hrc equal }) weights }) children })
        (snd member q hq)
        where
        target : Ω♯ (ℓ-suc ℓ)
        target = ∃̄[ r ∶ S ] Below B R z r q ∧̃ Witness y r
        follow : (r s c : S) → ⟨ Below B R z r q ⟩♯ → ⟨ Entry s c choiceRoot ⟩♯
          → ⟨ Entry r c R ⟩♯ → ⟨ EqForce B R z r y s ⟩♯ → ⟨ target ⟩♯
        follow r s c hr entry hrc equal = map¬¬
          (λ { (t , source , minimum) → r , hr , ∣ s , ∣ t , equal ,
            source-lower t c r (fst (snd reading)) (fst hr , fst (snd hr) , hrc) source ,
            Minimum.minimum-lower A W s t c r (fst (snd reading))
              (fst hr , fst (snd hr) , hrc) minimum ∣¬¬ ∣¬¬ }) (snd (snd reading))
          where
          reading = subst ⟨_⟩♯ (choice-root-entry s c) entry
