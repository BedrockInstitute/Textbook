{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.MinimalSelection {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; Term; var; con; _∈̇_; _∧̇_; _⇒̇_; ¬̇_; ∃̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; instantiate; instantiate-reading; Fits )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.WellOrder 𝒮 using ( WellOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.ConditionOrder
import Forcing.RegularOpenSyntax
import Forcing.OrdinaryOperations

open hPropView 𝒮
open At S id using ( _⊨_ )

module WithSeparation
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ)))) where

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; Lower; Neg; below-refl; below-trans )
    private module Syntax = Forcing.RegularOpenSyntax.AtParameters 𝒮 B R z using ( below-formula-reading; belowFormula )

    private
      parameters : ∀ {n} → Fin n → Fin n → Fin 2 → Term S n
      parameters p s zero = var p
      parameters p s (suc zero) = var s

      parameters-fit : ∀ {n} (p s : Fin n) (γ : Vec S n)
        → Fits (parameters p s) γ (lookup p γ ∷ lookup s γ ∷ [])
      parameters-fit p s γ zero = refl
      parameters-fit p s γ (suc zero) = refl

      relationParameters : ∀ {n} → S → Fin n → Fin n → Fin 3 → Term S n
      relationParameters T t s zero = var t
      relationParameters T t s (suc zero) = var s
      relationParameters T t s (suc (suc zero)) = con T

      relation-fit : ∀ {n} (T : S) (t s : Fin n) (γ : Vec S n)
        → Fits (relationParameters T t s) γ (lookup t γ ∷ lookup s γ ∷ T ∷ [])
      relation-fit T t s γ zero = refl
      relation-fit T t s γ (suc zero) = refl
      relation-fit T t s γ (suc (suc zero)) = refl

      relationFormula : ∀ {n} → S → Fin n → Fin n → Formula S n
      relationFormula T t s = instantiate (relationParameters T t s)
        (entryAt zero (suc zero) (suc (suc zero)))

      relation-reading : ∀ {n} (T : S) (t s : Fin n) (γ : Vec S n)
        → (γ ⊨ relationFormula T t s) ≡ Entry (lookup t γ) (lookup s γ) T
      relation-reading T t s γ = instantiate-reading (relationParameters T t s)
        (entryAt zero (suc zero) (suc (suc zero))) γ
        (lookup t γ ∷ lookup s γ ∷ T ∷ []) (relation-fit T t s γ)

    module OnFamily (A T : S) (well : ⟨ WellOrder A T ⟩) (ψ : Formula S 2)
      (lower : (s : S) → ⟨ s ∈ˢ A ⟩ → ⟨ Conditions.Lower (λ p → (p ∷ s ∷ []) ⊨ ψ) ⟩) where

      Predicate : S → S → hProp ℓ
      Predicate s p = (p ∷ s ∷ []) ⊨ ψ

      Possible : S → S → hProp ℓ
      Possible s p = ∃[ r ∶ S ] Below B R z r p ⊓ Predicate s r

      Chosen : S → S → hProp ℓ
      Chosen s p = (s ∈ˢ A) ⊓ (Predicate s p ⊓
        (∀[ t ∶ S ] (t ∈ˢ A) ⇒ (Entry t s T ⇒ (Possible t p ⇒ ⊥ {ℓ}))))

      possibleFormula : Formula S 2
      possibleFormula = ∃̇ (Syntax.belowFormula zero (suc zero)
        ∧̇ instantiate (parameters zero (suc (suc zero))) ψ)

      possible-reading : (s p : S) → ((p ∷ s ∷ []) ⊨ possibleFormula) ≡ Possible s p
      possible-reading s p = cong (λ P → ∃[ r ∶ S ] P r)
        (funExt (λ r → cong₂ _⊓_
          (Syntax.below-formula-reading zero (suc zero) (r ∷ p ∷ s ∷ []))
          (instantiate-reading (parameters zero (suc (suc zero))) ψ
            (r ∷ p ∷ s ∷ []) (r ∷ s ∷ [])
            (parameters-fit zero (suc (suc zero)) (r ∷ p ∷ s ∷ [])))))

      chosenFormula : Formula S 2
      chosenFormula = (var (suc zero) ∈̇ con A) ∧̇ (ψ ∧̇
        ∀̇∈ (con A) (relationFormula T zero (suc (suc zero)) ⇒̇
          ¬̇ instantiate (parameters (suc zero) zero) possibleFormula))

      chosen-reading : (s p : S) → ((p ∷ s ∷ []) ⊨ chosenFormula) ≡ Chosen s p
      chosen-reading s p = cong (λ Q → (s ∈ˢ A) ⊓ (Predicate s p ⊓ Q))
        (cong (λ Q → ∀[ t ∶ S ] (t ∈ˢ A) ⇒ Q t)
          (funExt (λ t → cong₂ _⇒_
            (relation-reading T zero (suc (suc zero)) (t ∷ p ∷ s ∷ []))
            (cong (_⇒ ⊥ {ℓ})
              (instantiate-reading (parameters (suc zero) zero) possibleFormula
                (t ∷ p ∷ s ∷ []) (p ∷ t ∷ [])
                (parameters-fit (suc zero) zero (t ∷ p ∷ s ∷ []))
                ∙ possible-reading t p)))))

      possible-extends : (s p q : S) → ⟨ p ∈ˢ B ⟩ → ⟨ Below B R z q p ⟩
        → ⟨ Possible s q ⟩ → ⟨ Possible s p ⟩
      possible-extends s p q hp below = map₁ (λ { (r , hr , forced) →
        r , Conditions.below-trans p q r hp hr below , forced })

      chosen-lower : (s : S) → ⟨ Conditions.Lower (Chosen s) ⟩
      chosen-lower s p q hp hq (hs , forced , earliest) = hs , lower s hs p q hp hq forced ,
        λ t ht earlier possible → earliest t ht earlier (possible-extends t p q hp hq possible)

      chosen-compatible : (p q s t r : S) → ⟨ p ∈ˢ B ⟩ → ⟨ q ∈ˢ B ⟩
        → ⟨ Chosen s p ⟩ → ⟨ Chosen t q ⟩
        → ⟨ Below B R z r p ⟩ → ⟨ Below B R z r q ⟩ → s ≡ t
      chosen-compatible p q s t r hp hq (hs , left , left-first) (ht , right , right-first) hrp hrq =
        rec₁ (isSetS s t)
          (λ { (inl same) → reflect s t same
             ; (inr compared) → rec₁ (isSetS s t)
                 (λ { (inl earlier) → ⊥*-rec (right-first s hs earlier
                   ∣ r , hrq , lower s hs p r hp hrp left ∣₁)
                    ; (inr earlier) → ⊥*-rec (left-first t ht earlier
                   ∣ r , hrp , lower t ht q r hq hrq right ∣₁) }) compared })
          (fst (snd (snd well)) s hs t ht)

      private
        candidateParameters : S → Fin 2 → Term S 1
        candidateParameters p zero = con p
        candidateParameters p (suc zero) = var zero

        candidate-fit : (p s : S) → Fits (candidateParameters p) (s ∷ []) (p ∷ s ∷ [])
        candidate-fit p s zero = refl
        candidate-fit p s (suc zero) = refl

      candidates : S → S
      candidates p = ℩ (separate A (instantiate (candidateParameters p) possibleFormula))

      candidates-reading : (p s : S) → (s ∈ˢ candidates p) ≡ ((s ∈ˢ A) ⊓ Possible s p)
      candidates-reading p s = ℩-spec (separate A (instantiate (candidateParameters p) possibleFormula)) s
        ∙ cong ((s ∈ˢ A) ⊓_)
          (instantiate-reading (candidateParameters p) possibleFormula (s ∷ []) (p ∷ s ∷ [])
            (candidate-fit p s) ∙ possible-reading s p)

      chosen-dense : (s p : S) → ⟨ s ∈ˢ A ⟩ → ⟨ p ∈ˢ B ⟩ → ⟨ Predicate s p ⟩
        → ⟨ Conditions.Dense (λ q → ∃[ t ∶ S ] Chosen t q) p ⟩
      chosen-dense s p hs hp forced q hq = rec₁ result-isProp minimum
        (snd (snd (snd well)) (candidates q) (bounded , nonempty))
        where
        Result = ∃[ r ∶ S ] Below B R z r q ⊓ (∃[ t ∶ S ] Chosen t r)
        result-isProp = ⟨ Result ⟩isProp

        bounded : ⟨ candidates q ⊆ˢ A ⟩
        bounded t ht = fst (subst ⟨_⟩ (candidates-reading q t) ht)

        nonempty : ⟨ ∃[ t ∶ S ] t ∈ˢ candidates q ⟩
        nonempty = ∣ s , subst ⟨_⟩ (sym (candidates-reading q s))
          (hs , ∣ q , Conditions.below-refl q (fst hq) (fst (snd hq)) , lower s hs p q hp hq forced ∣₁) ∣₁

        minimum : Σ[ t ∶ S ] (⟨ t ∈ˢ candidates q ⟩ ×
          ((u : S) → ⟨ u ∈ˢ candidates q ⟩ → ⟨ Entry u t T ⟩ → ⟨ ⊥ {ℓ} ⟩)) → ⟨ Result ⟩
        minimum (t , ht , earliest) = map₁
          (λ { (r , hr , body) → r , hr , ∣ t , member , body ,
            (λ u hu before possible → earliest u
              (subst ⟨_⟩ (sym (candidates-reading q u))
                (hu , possible-extends u q r (fst hq) hr possible)) before) ∣₁ })
          (snd (subst ⟨_⟩ (candidates-reading q t) ht))
          where
          member = fst (subst ⟨_⟩ (candidates-reading q t) ht)

module FromZFC (model : OrdinaryZFC) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( hasSeparation )
  open WithSeparation (OrdinaryZFC.equality-reflects model) Sets.hasSeparation public
