{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.RecursionRange {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _⇒̇_; ∃̇_; ∀̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; unary; unary-reading )
open import Forcing.RecursionSyntax 𝒮 using ( Result; module WithRelation )
import Forcing.OrdinaryOperations
import Forcing.GraphOperations
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithPredecessors (ρ : Formula S 2) where

  open WithRelation ρ using ( Before; beforeAt; before-reading; Domain; Compatible; Operator )

  Body : S → S → S → Ω♯ (ℓ-suc ℓ)
  Body F x z = ∃̄[ y ∶ S ] Before y x ∧̃ Entry y z F

  bodyAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
  bodyAt F x z = ∃̇ (beforeAt zero (suc x) ∧̇ entryAt zero (suc z) (suc F))

  body-reading : ∀ {n} (F x z : Fin n) (γ : Vec S n)
    → (γ ⊨ bodyAt F x z) ≡ Body (lookup F γ) (lookup x γ) (lookup z γ)
  body-reading F x z γ = cong (λ P → ∃̄[ y ∶ S ] P y)
    (funExt (λ y → cong (_∧̃ Entry y (lookup z γ) (lookup F γ))
      (before-reading zero (suc x) (y ∷ γ))))

  RangeStep : S → S → S → Ω♯ (ℓ-suc ℓ)
  RangeStep F x t = ∀̃[ z ∶ S ] ((z ∈ˢ t) ⇒̃ Body F x z) ∧̃ (Body F x z ⇒̃ (z ∈ˢ t))

  rangeStep : Formula S 3
  rangeStep = ∀̇ (((var zero ∈̇ var (suc zero))
      ⇒̇ bodyAt (suc (suc (suc zero))) (suc (suc zero)) zero)
    ∧̇ (bodyAt (suc (suc (suc zero))) (suc (suc zero)) zero
      ⇒̇ (var zero ∈̇ var (suc zero))))

  range-step-reading : (F x t : S) → Result rangeStep F x t ≡ RangeStep F x t
  range-step-reading F x t = cong (λ P → ∀̃[ z ∶ S ] P z)
    (funExt (λ z → cong₂ _∧̃_
      (cong ((z ∈ˢ t) ⇒̃_) (body-reading (suc (suc (suc zero))) (suc (suc zero)) zero (z ∷ t ∷ x ∷ F ∷ [])))
      (cong (_⇒̃ (z ∈ˢ t)) (body-reading (suc (suc (suc zero))) (suc (suc zero)) zero (z ∷ t ∷ x ∷ F ∷ [])))))

  module FromTheory
    (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
    (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
    (models : ModelsZF) (describes : DefinableDescription) where

    private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( extensional; hasPair; hasSeparation; hasUnion )
    private module Operations = Forcing.GraphOperations.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( entry-range; range )

    private
      formula : S → S → Formula S 1
      formula F x = unary (bodyAt (suc (suc zero)) (suc zero) zero) (x ∷ F ∷ [])

      formula-reading : (F x z : S) → ((z ∷ []) ⊨ formula F x) ≡ Body F x z
      formula-reading F x z = unary-reading (bodyAt (suc (suc zero)) (suc zero) zero) (x ∷ F ∷ []) z
        ∙ body-reading (suc (suc zero)) (suc zero) zero (z ∷ x ∷ F ∷ [])

    value : S → S → S
    value F x = ℩ (Sets.hasSeparation (Operations.range F) (formula F x))

    value-reading : (F x z : S) → (z ∈ˢ value F x) ≡ Body F x z
    value-reading F x z = Ω♯≡
      (λ hz → subst ⟨_⟩♯ (formula-reading F x z) (snd (subst ⟨_⟩♯ (℩-spec supplier z) hz)))
      (λ body → subst ⟨_⟩♯ (sym (℩-spec supplier z))
        (rec¬¬ (z ∈ˢ Operations.range F)
          (λ { (y , before , entry) → Operations.entry-range F y z entry }) body ,
          subst ⟨_⟩♯ (sym (formula-reading F x z)) body))
      where
      supplier = Sets.hasSeparation (Operations.range F) (formula F x)

    private
      transfer : (F G x z : S) → ⟨ Domain G x ⟩♯ → ⟨ Compatible F G x ⟩♯
        → ⟨ Body F x z ⟩♯ → ⟨ Body G x z ⟩♯
      transfer F G x z domain agrees = rec¬¬ (Body G x z)
        (λ { (y , before , entry) → map¬¬ (λ { (t , target) → y , before ,
          subst (λ v → ⟨ Entry y v G ⟩♯) (sym (reflect z t (agrees y before z t (entry , target)))) target })
          (domain y before) })

    operator : (D : S) → Operator D rangeStep
    operator D = record
      { total = λ F x hx domain → ∣ value F x , subst ⟨_⟩♯ (sym (range-step-reading F x (value F x)))
          (λ z → (λ hz → subst ⟨_⟩♯ (value-reading F x z) hz) ,
            (λ body → subst ⟨_⟩♯ (sym (value-reading F x z)) body)) ∣¬¬
      ; relocate = λ F G x t hx domainF domainG agrees result → subst ⟨_⟩♯ (sym (range-step-reading G x t))
          (λ z → (λ hz → transfer F G x z domainG agrees
            (fst (subst ⟨_⟩♯ (range-step-reading F x t) result z) hz)) ,
            (λ body → snd (subst ⟨_⟩♯ (range-step-reading F x t) result z)
              (transfer G F x z domainF
                (λ y before s a (hs , ha) → realize s a (sym (reflect a s (agrees y before a s (ha , hs))))) body)))
      ; functional = λ F x s t hx domain hs ht → realize s t (Sets.extensional
          (λ z → Ω♯≡
            (λ hz → snd (subst ⟨_⟩♯ (range-step-reading F x t) ht z)
              (fst (subst ⟨_⟩♯ (range-step-reading F x s) hs z) hz))
            (λ hz → snd (subst ⟨_⟩♯ (range-step-reading F x s) hs z)
              (fst (subst ⟨_⟩♯ (range-step-reading F x t) ht z) hz))))
      }
