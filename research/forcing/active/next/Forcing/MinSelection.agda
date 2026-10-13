{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.MinSelection {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; ℩; ℩-spec )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; unary; unary-reading )
open import Forcing.AtomicSyntax 𝒮 using ( Below; belowAt; MemForce; memForceAt )
open import Forcing.FoundationForcing 𝒮 using ( Possible; possibleFormula; possible-reading )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.WellOrder 𝒮 using ( WellOrder )
import Forcing.ConditionOrder
import Forcing.AtomicRegularity
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

MinMember : (B R z A W p s t : S) → Ω♯ (ℓ-suc ℓ)
MinMember B R z A W p s t = (s ∈ˢ A) ∧̃ (MemForce B R z p s t
  ∧̃ (∀̃[ a ∶ S ] (a ∈ˢ A) ⇒̃ (Entry a s W ⇒̃
    (∀̃[ q ∶ S ] Below B R z q p ⇒̃ (MemForce B R z q a t ⇒̃ ⊥̃)))))

minMemberAt : ∀ {n} → (B R z A W p s t : Fin n) → Formula S n
minMemberAt B R z A W p s t = (var s ∈̇ var A) ∧̇ (memForceAt B R z p s t ∧̇
  ∀̇∈ (var A) (entryAt zero (suc s) (suc W) ⇒̇
    ∀̇ (belowAt (suc (suc B)) (suc (suc R)) (suc (suc z)) zero (suc (suc p)) ⇒̇
      (memForceAt (suc (suc B)) (suc (suc R)) (suc (suc z)) zero (suc zero)
        (suc (suc t)) ⇒̇ ⊥̇))))

private
  i₀ i₁ i₂ i₃ i₄ i₅ i₆ i₇ : Fin 8
  i₀ = zero
  i₁ = suc zero
  i₂ = suc (suc zero)
  i₃ = suc (suc (suc zero))
  i₄ = suc (suc (suc (suc zero)))
  i₅ = suc (suc (suc (suc (suc zero))))
  i₆ = suc (suc (suc (suc (suc (suc zero)))))
  i₇ = suc (suc (suc (suc (suc (suc (suc zero))))))

minimumFormula : (B R z A W t : S) → Formula S 1
minimumFormula B R z A W t = unary (∃̇ minMemberAt i₇ i₆ i₅ i₄ i₃ i₁ i₀ i₂)
  (t ∷ W ∷ A ∷ z ∷ R ∷ B ∷ [])

minimum-reading : (B R z A W t p : S)
  → ((p ∷ []) ⊨ minimumFormula B R z A W t) ≡ (∃̄[ s ∶ S ] MinMember B R z A W p s t)
minimum-reading B R z A W t p = unary-reading
  (∃̇ minMemberAt i₇ i₆ i₅ i₄ i₃ i₁ i₀ i₂) (t ∷ W ∷ A ∷ z ∷ R ∷ B ∷ []) p

module WithSeparation
  (separate : (A : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ A) ∧̃ ((x ∷ []) ⊨ φ)))) where

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; below-refl; below-trans )
    private module Regularity = Forcing.AtomicRegularity.AtOrder 𝒮 B R z order using ( membership-lower )

    minimum-lower : (A W s t p q : S) → ⟨ p ∈ˢ B ⟩♯ → ⟨ Below B R z q p ⟩♯
      → ⟨ MinMember B R z A W p s t ⟩♯ → ⟨ MinMember B R z A W q s t ⟩♯
    minimum-lower A W s t p q hp hq h = fst h ,
      Regularity.membership-lower s t p q hp hq (fst (snd h)) ,
      λ a ha earlier r hr forced → snd (snd h) a ha earlier r
        (Conditions.below-trans p q r hp hr hq) forced

    minimum-density : (A W : S) → ⟨ WellOrder A W ⟩♯ → (p s t : S)
      → ⟨ s ∈ˢ A ⟩♯ → ⟨ MemForce B R z p s t ⟩♯
      → ⟨ Conditions.Dense (λ q → ∃̄[ a ∶ S ] MinMember B R z A W q a t) p ⟩♯
    minimum-density A W well-ordered p s t hsA forced q hq = rec¬¬ target
      (λ { (a , haD , minimal) →
        let decoded = subst ⟨_⟩♯ (reading a) haD
        in rec¬¬ target (λ { (r , hrq , ham) →
          ∣ r , hrq , ∣ a , fst decoded , ham ,
            (λ v hv earlier l hl hvm → minimal v
              (subst ⟨_⟩♯ (sym (reading v))
                (hv , ∣ l , Conditions.below-trans q r l (fst hq) hl hrq , hvm ∣¬¬))
              earlier) ∣¬¬ ∣¬¬ }) (snd decoded) })
      (snd (snd (snd well-ordered)) D
        ((λ a ha → fst (subst ⟨_⟩♯ (reading a) ha)) ,
          ∣ s , subst ⟨_⟩♯ (sym (reading s))
            (hsA , ∣ q , Conditions.below-refl q (fst hq) (fst (snd hq)) ,
              Regularity.membership-lower s t p q (fst forced) hq forced ∣¬¬) ∣¬¬))
      where
      D = ℩ (separate A (possibleFormula B R z q t))
      reading : (a : S) → (a ∈ˢ D) ≡ ((a ∈ˢ A) ∧̃ Possible B R z q a t)
      reading a = ℩-spec (separate A (possibleFormula B R z q t)) a
        ∙ cong ((a ∈ˢ A) ∧̃_) (possible-reading B R z q t a)
      target : Ω♯ (ℓ-suc ℓ)
      target = ∃̄[ r ∶ S ] Below B R z r q ∧̃ (∃̄[ a ∶ S ] MinMember B R z A W r a t)
