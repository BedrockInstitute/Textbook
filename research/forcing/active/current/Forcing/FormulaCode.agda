{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.FormulaCode {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax
  using ( Formula; Term; con; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Semantics 𝒮 using ( module At )
open import Forcing.Coding 𝒮 using ( instantiate; instantiate-reading; Fits; unary; unary-reading )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce; MemForce; Below; eqForceAt; memForceAt; belowAt )
open import Forcing.Names 𝒮 using ( Name; nameAt )
open import Forcing.Definability 𝒮 using ( Defined; from-reading )
open import Cubical.Data.Empty using () renaming ( elim to ⊥₀-elim )

open hPropView 𝒮
open At S id using ( _⊨_; ⟦_⟧ )

private
  shift₄ : ∀ {n} → Fin n → Fin (suc (suc (suc (suc n))))
  shift₄ i = suc (suc (suc (suc i)))

  i₀ i₁ i₂ i₃ i₄ : ∀ {n} → Fin (suc (suc (suc (suc (suc n)))))
  i₀ = zero
  i₁ = suc zero
  i₂ = suc (suc zero)
  i₃ = suc (suc (suc zero))
  i₄ = suc (suc (suc (suc zero)))

  recondition : ∀ {n} → Fin (4 + n) → Term S (5 + n)
  recondition zero = var zero
  recondition (suc i) = var (suc (suc i))

  namedPermutation : ∀ {n} → Fin (5 + n) → Term S (5 + n)
  namedPermutation zero = var i₁
  namedPermutation (suc zero) = var i₂
  namedPermutation (suc (suc zero)) = var i₃
  namedPermutation (suc (suc (suc zero))) = var i₄
  namedPermutation (suc (suc (suc (suc zero)))) = var i₀
  namedPermutation (suc (suc (suc (suc (suc i))))) = var (suc (shift₄ i))

negCode : ∀ {n} → Formula S (4 + n) → Formula S (4 + n)
negCode C = ∀̇ (belowAt i₄ i₃ i₂ i₀ i₁ ⇒̇ (instantiate recondition C ⇒̇ ⊥̇))

impCode : ∀ {n} → Formula S (4 + n) → Formula S (4 + n) → Formula S (4 + n)
impCode C D = negCode (C ∧̇ negCode D)

allCode : ∀ {n} → Formula S (5 + n) → Formula S (4 + n)
allCode C = ∀̇ (nameAt i₄ i₀ ⇒̇ instantiate namedPermutation C)

someCode : ∀ {n} → Formula S (5 + n) → Formula S (4 + n)
someCode C = ∃̇ (nameAt i₄ i₀ ∧̇ instantiate namedPermutation C)

module Parameters (B R z : S) where

  frame : ∀ {n} → Vec S n → S → Vec S (4 + n)
  frame γ p = p ∷ z ∷ R ∷ B ∷ γ

  Code : ∀ {n} → Formula S (4 + n) → Vec S n → S → hProp ℓ
  Code C γ p = frame γ p ⊨ C

  defined-code : ∀ {n} (C : Formula S (4 + n)) (γ : Vec S n) → Defined (Code C γ)
  defined-code C γ = from-reading (Code C γ) (unary C (z ∷ R ∷ B ∷ γ))
    (λ p → unary-reading C (z ∷ R ∷ B ∷ γ) p)

  private
    recondition-fits : ∀ {n} (γ : Vec S n) (p q : S)
      → Fits recondition (q ∷ frame γ p) (frame γ q)
    recondition-fits γ p q zero = refl
    recondition-fits γ p q (suc i) = refl

    named-fits : ∀ {n} (γ : Vec S n) (p x : S)
      → Fits namedPermutation (x ∷ frame γ p) (frame (x ∷ γ) p)
    named-fits γ p x zero = refl
    named-fits γ p x (suc zero) = refl
    named-fits γ p x (suc (suc zero)) = refl
    named-fits γ p x (suc (suc (suc zero))) = refl
    named-fits γ p x (suc (suc (suc (suc zero)))) = refl
    named-fits γ p x (suc (suc (suc (suc (suc i))))) = refl

  neg-reading : ∀ {n} (C : Formula S (4 + n)) (γ : Vec S n) (p : S)
    → Code (negCode C) γ p ≡ (∀[ q ∶ S ] Below B R z q p ⇒ (Code C γ q ⇒ ⊥ {ℓ}))
  neg-reading C γ p = cong (λ P → ∀[ q ∶ S ] Below B R z q p ⇒ (P q ⇒ ⊥ {ℓ}))
    (funExt (λ q → instantiate-reading recondition C (q ∷ frame γ p) (frame γ q)
      (recondition-fits γ p q)))

  all-reading : ∀ {n} (C : Formula S (5 + n)) (γ : Vec S n) (p : S)
    → Code (allCode C) γ p ≡ (∀[ x ∶ S ] Name B x ⇒ Code C (x ∷ γ) p)
  all-reading C γ p = cong (λ P → ∀[ x ∶ S ] Name B x ⇒ P x)
    (funExt (λ x → instantiate-reading namedPermutation C (x ∷ frame γ p) (frame (x ∷ γ) p)
      (named-fits γ p x)))

  some-reading : ∀ {n} (C : Formula S (5 + n)) (γ : Vec S n) (p : S)
    → Code (someCode C) γ p ≡ (∃[ x ∶ S ] Name B x ⊓ Code C (x ∷ γ) p)
  some-reading C γ p = cong (λ P → ∃[ x ∶ S ] Name B x ⊓ P x)
    (funExt (λ x → instantiate-reading namedPermutation C (x ∷ frame γ p) (frame (x ∷ γ) p)
      (named-fits γ p x)))

  module WithConstants {κ} (K : Type κ) (ι : K → S) where

    private module Source = At K ι using ( ⟦_⟧ )

    weaken : ∀ {n} → Term K n → Term K (suc n)
    weaken (con a) = con a
    weaken (var i) = var (suc i)

    termCode : ∀ {n} → Term K n → Term S (4 + n)
    termCode (con a) = con (ι a)
    termCode (var i) = var (shift₄ i)

    term-reading : ∀ {n} (t : Term K n) (γ : Vec S n) (p : S)
      → ⟦ termCode t ⟧ (frame γ p) ≡ Source.⟦ t ⟧ γ
    term-reading (con a) γ p = refl
    term-reading (var i) γ p = refl

    private
      j₀ j₁ j₂ j₃ j₄ j₅ : Fin 6
      j₀ = zero
      j₁ = suc zero
      j₂ = suc (suc zero)
      j₃ = suc (suc (suc zero))
      j₄ = suc (suc (suc (suc zero)))
      j₅ = suc (suc (suc (suc (suc zero))))

      atomicParameters : ∀ {n} → Term K n → Term K n → Fin 6 → Term S (4 + n)
      atomicParameters t u zero = var zero
      atomicParameters t u (suc zero) = termCode t
      atomicParameters t u (suc (suc zero)) = termCode u
      atomicParameters t u (suc (suc (suc zero))) = var (suc zero)
      atomicParameters t u (suc (suc (suc (suc zero)))) = var (suc (suc zero))
      atomicParameters t u (suc (suc (suc (suc (suc zero))))) = var (suc (suc (suc zero)))

      atomic-fits : ∀ {n} (t u : Term K n) (γ : Vec S n) (p : S)
        → Fits (atomicParameters t u) (frame γ p)
          (p ∷ Source.⟦ t ⟧ γ ∷ Source.⟦ u ⟧ γ ∷ z ∷ R ∷ B ∷ [])
      atomic-fits t u γ p zero = refl
      atomic-fits t u γ p (suc zero) = term-reading t γ p
      atomic-fits t u γ p (suc (suc zero)) = term-reading u γ p
      atomic-fits t u γ p (suc (suc (suc zero))) = refl
      atomic-fits t u γ p (suc (suc (suc (suc zero)))) = refl
      atomic-fits t u γ p (suc (suc (suc (suc (suc zero))))) = refl

    memCode : ∀ {n} → Term K n → Term K n → Formula S (4 + n)
    memCode t u = instantiate (atomicParameters t u) (memForceAt j₅ j₄ j₃ j₀ j₁ j₂)

    eqCode : ∀ {n} → Term K n → Term K n → Formula S (4 + n)
    eqCode t u = instantiate (atomicParameters t u) (eqForceAt j₅ j₄ j₃ j₀ j₁ j₂)

    code-mem-reading : ∀ {n} (t u : Term K n) (γ : Vec S n) (p : S)
      → Code (memCode t u) γ p ≡ MemForce B R z p (Source.⟦ t ⟧ γ) (Source.⟦ u ⟧ γ)
    code-mem-reading t u γ p = instantiate-reading (atomicParameters t u)
      (memForceAt j₅ j₄ j₃ j₀ j₁ j₂) (frame γ p)
      (p ∷ Source.⟦ t ⟧ γ ∷ Source.⟦ u ⟧ γ ∷ z ∷ R ∷ B ∷ []) (atomic-fits t u γ p)

    code-eq-reading : ∀ {n} (t u : Term K n) (γ : Vec S n) (p : S)
      → Code (eqCode t u) γ p ≡ EqForce B R z p (Source.⟦ t ⟧ γ) (Source.⟦ u ⟧ γ)
    code-eq-reading t u γ p = instantiate-reading (atomicParameters t u)
      (eqForceAt j₅ j₄ j₃ j₀ j₁ j₂) (frame γ p)
      (p ∷ Source.⟦ t ⟧ γ ∷ Source.⟦ u ⟧ γ ∷ z ∷ R ∷ B ∷ []) (atomic-fits t u γ p)

    forceCode : ∀ {n} → Formula K n → Formula S (4 + n)
    forceCode (t ∈̇ u) = memCode t u
    forceCode (t ≐ u) = eqCode t u
    forceCode (φ ∧̇ ψ) = forceCode φ ∧̇ forceCode ψ
    forceCode (φ ∨̇ ψ) = negCode (negCode (forceCode φ) ∧̇ negCode (forceCode ψ))
    forceCode (φ ⇒̇ ψ) = impCode (forceCode φ) (forceCode ψ)
    forceCode ⊥̇ = ⊥̇
    forceCode (∃̇ φ) = negCode (allCode (negCode (forceCode φ)))
    forceCode (∀̇ φ) = allCode (forceCode φ)
    forceCode (∀̇∈ t φ) = allCode (impCode (memCode (var zero) (weaken t)) (forceCode φ))
    forceCode (∃̇∈ t φ) = negCode (allCode (negCode (memCode (var zero) (weaken t) ∧̇ forceCode φ)))

    opaque
      Forces : ∀ {n} → Formula K n → Vec S n → S → hProp ℓ
      Forces φ = Code (forceCode φ)

    opaque
      unfolding Forces

      forces-reading : ∀ {n} (φ : Formula K n) (γ : Vec S n) (p : S) → Forces φ γ p ≡ Code (forceCode φ) γ p
      forces-reading φ γ p = refl

      code-forces : ∀ {n} (φ ψ : Formula K n) → forceCode φ ≡ forceCode ψ
        → (γ : Vec S n) (p : S) → Forces φ γ p ≡ Forces ψ γ p
      code-forces φ ψ same γ p = cong (λ C → Code C γ p) same

      mem-reading : ∀ {n} (t u : Term K n) (γ : Vec S n) (p : S)
        → Forces (t ∈̇ u) γ p ≡ MemForce B R z p (Source.⟦ t ⟧ γ) (Source.⟦ u ⟧ γ)
      mem-reading t u γ p = code-mem-reading t u γ p

      eq-reading : ∀ {n} (t u : Term K n) (γ : Vec S n) (p : S)
        → Forces (t ≐ u) γ p ≡ EqForce B R z p (Source.⟦ t ⟧ γ) (Source.⟦ u ⟧ γ)
      eq-reading t u γ p = code-eq-reading t u γ p

      defined-forces : ∀ {n} (φ : Formula K n) (γ : Vec S n) → Defined (Forces φ γ)
      defined-forces φ γ = defined-code (forceCode φ) γ

  empty-constants : ∀ {n} (ι ι' : ⊥₀ → S) (φ : Formula ⊥₀ n) (γ : Vec S n) (p : S)
    → WithConstants.Forces ⊥₀ ι φ γ p ≡ WithConstants.Forces ⊥₀ ι' φ γ p
  empty-constants ι ι' φ γ p = cong (λ κ → WithConstants.Forces ⊥₀ κ φ γ p) (funExt ⊥₀-elim)
