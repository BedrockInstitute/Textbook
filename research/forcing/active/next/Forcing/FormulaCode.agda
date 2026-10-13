{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.FormulaCode {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax
  using ( Formula; Term; con; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ¬̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Hyperdoctrine using ( Subst; _⟨_⟩ₜ; _⟪_⟫; wkₜ; ⇑ )
open import FOL.Manipulation.Renaming using ( ren; renameFo )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.Coding 𝒮 using ( instantiate; instantiate-reading; Fits; unary; unary-reading )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce; MemForce; Below; eqForceAt; memForceAt; belowAt )
open import Forcing.Names 𝒮 using ( Name; nameAt )
open import Forcing.Definability 𝒮 using ( Defined; from-reading )
open import Cubical.Data.Empty using () renaming ( elim to ⊥₀-elim )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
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

impCode : ∀ {n} → Formula S (4 + n) → Formula S (4 + n) → Formula S (4 + n)
impCode C D = ∀̇ (belowAt i₄ i₃ i₂ i₀ i₁ ⇒̇ (instantiate recondition C ⇒̇ instantiate recondition D))

negCode : ∀ {n} → Formula S (4 + n) → Formula S (4 + n)
negCode C = impCode C ⊥̇

allCode : ∀ {n} → Formula S (5 + n) → Formula S (4 + n)
allCode C = ∀̇ (nameAt i₄ i₀ ⇒̇ instantiate namedPermutation C)

someCode : ∀ {n} → Formula S (5 + n) → Formula S (4 + n)
someCode C = ∃̇ (nameAt i₄ i₀ ∧̇ instantiate namedPermutation C)

module Parameters (B R z : S) where

  Imp : (S → Ω♯ (ℓ-suc ℓ)) → (S → Ω♯ (ℓ-suc ℓ)) → S → Ω♯ (ℓ-suc ℓ)
  Imp P Q p = ∀̃[ q ∶ S ] Below B R z q p ⇒̃ (P q ⇒̃ Q q)

  Neg : (S → Ω♯ (ℓ-suc ℓ)) → S → Ω♯ (ℓ-suc ℓ)
  Neg P = Imp P (λ _ → ⊥̃)

  All : (S → Ω♯ (ℓ-suc ℓ)) → Ω♯ (ℓ-suc ℓ)
  All P = ∀̃[ x ∶ S ] Name B x ⇒̃ P x

  frame : ∀ {n} → Vec S n → S → Vec S (4 + n)
  frame γ p = p ∷ z ∷ R ∷ B ∷ γ

  Code : ∀ {n} → Formula S (4 + n) → Vec S n → S → Ω♯ (ℓ-suc ℓ)
  Code C γ p = frame γ p ⊨ C

  defined-code : ∀ {n} (C : Formula S (4 + n)) (γ : Vec S n) → Defined (Code C γ)
  defined-code C γ = from-reading (Code C γ) (unary C (z ∷ R ∷ B ∷ γ)) (unary-reading C (z ∷ R ∷ B ∷ γ))

  private
    recondition-fits : ∀ {n} (γ : Vec S n) (p q : S) → Fits recondition (q ∷ frame γ p) (frame γ q)
    recondition-fits γ p q zero = refl
    recondition-fits γ p q (suc i) = refl

    named-fits : ∀ {n} (γ : Vec S n) (p x : S) → Fits namedPermutation (x ∷ frame γ p) (frame (x ∷ γ) p)
    named-fits γ p x zero = refl
    named-fits γ p x (suc zero) = refl
    named-fits γ p x (suc (suc zero)) = refl
    named-fits γ p x (suc (suc (suc zero))) = refl
    named-fits γ p x (suc (suc (suc (suc zero)))) = refl
    named-fits γ p x (suc (suc (suc (suc (suc i))))) = refl

  imp-reading : ∀ {n} (C D : Formula S (4 + n)) (γ : Vec S n) (P Q : S → Ω♯ (ℓ-suc ℓ))
    → ((q : S) → Code C γ q ≡ P q) → ((q : S) → Code D γ q ≡ Q q) → (p : S) → Code (impCode C D) γ p ≡ Imp P Q p
  imp-reading C D γ P Q e f p = cong (λ F → ∀̃[ q ∶ S ] Below B R z q p ⇒̃ F q) (funExt λ q → cong₂ _⇒̃_
    (instantiate-reading recondition C (q ∷ frame γ p) (frame γ q) (recondition-fits γ p q) ∙ e q)
    (instantiate-reading recondition D (q ∷ frame γ p) (frame γ q) (recondition-fits γ p q) ∙ f q))

  neg-reading : ∀ {n} (C : Formula S (4 + n)) (γ : Vec S n) (P : S → Ω♯ (ℓ-suc ℓ))
    → ((q : S) → Code C γ q ≡ P q) → (p : S) → Code (negCode C) γ p ≡ Neg P p
  neg-reading C γ P e = imp-reading C ⊥̇ γ P (λ _ → ⊥̃) e (λ _ → refl)

  all-reading : ∀ {n} (C : Formula S (5 + n)) (γ : Vec S n) (P : S → S → Ω♯ (ℓ-suc ℓ))
    → ((x q : S) → Code C (x ∷ γ) q ≡ P x q) → (p : S) → Code (allCode C) γ p ≡ All (λ x → P x p)
  all-reading C γ P e p = cong (λ F → ∀̃[ x ∶ S ] Name B x ⇒̃ F x) (funExt λ x →
    instantiate-reading namedPermutation C (x ∷ frame γ p) (frame (x ∷ γ) p) (named-fits γ p x) ∙ e x p)

  some-reading : ∀ {n} (C : Formula S (5 + n)) (γ : Vec S n) (p : S)
    → Code (someCode C) γ p ≡ (∃̄[ x ∶ S ] Name B x ∧̃ Code C (x ∷ γ) p)
  some-reading C γ p = cong (λ F → ∃̄[ x ∶ S ] Name B x ∧̃ F x) (funExt λ x →
    instantiate-reading namedPermutation C (x ∷ frame γ p) (frame (x ∷ γ) p) (named-fits γ p x))

  module WithConstants {κ} (K : Type κ) (ι : K → S) where

    private module Source = At K ι using ( ⟦_⟧ )

    weaken : ∀ {n} → Term K n → Term K (suc n)
    weaken = wkₜ

    termCode : ∀ {n} → Term K n → Term S (4 + n)
    termCode (con a) = con (ι a)
    termCode (var i) = var (shift₄ i)

    term-reading : ∀ {n} (t : Term K n) (γ : Vec S n) (p : S) → ⟦ termCode t ⟧ (frame γ p) ≡ Source.⟦ t ⟧ γ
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
        → Fits (atomicParameters t u) (frame γ p) (p ∷ Source.⟦ t ⟧ γ ∷ Source.⟦ u ⟧ γ ∷ z ∷ R ∷ B ∷ [])
      atomic-fits t u γ p zero = refl
      atomic-fits t u γ p (suc zero) = term-reading t γ p
      atomic-fits t u γ p (suc (suc zero)) = term-reading u γ p
      atomic-fits t u γ p (suc (suc (suc zero))) = refl
      atomic-fits t u γ p (suc (suc (suc (suc zero)))) = refl
      atomic-fits t u γ p (suc (suc (suc (suc (suc zero))))) = refl

    memCode eqCode : ∀ {n} → Term K n → Term K n → Formula S (4 + n)
    memCode t u = instantiate (atomicParameters t u) (memForceAt j₅ j₄ j₃ j₀ j₁ j₂)
    eqCode t u = instantiate (atomicParameters t u) (eqForceAt j₅ j₄ j₃ j₀ j₁ j₂)

    code-mem-reading : ∀ {n} (t u : Term K n) (γ : Vec S n) (p : S)
      → Code (memCode t u) γ p ≡ MemForce B R z p (Source.⟦ t ⟧ γ) (Source.⟦ u ⟧ γ)
    code-mem-reading t u γ p = instantiate-reading (atomicParameters t u) (memForceAt j₅ j₄ j₃ j₀ j₁ j₂)
      (frame γ p) (p ∷ Source.⟦ t ⟧ γ ∷ Source.⟦ u ⟧ γ ∷ z ∷ R ∷ B ∷ []) (atomic-fits t u γ p)

    code-eq-reading : ∀ {n} (t u : Term K n) (γ : Vec S n) (p : S)
      → Code (eqCode t u) γ p ≡ EqForce B R z p (Source.⟦ t ⟧ γ) (Source.⟦ u ⟧ γ)
    code-eq-reading t u γ p = instantiate-reading (atomicParameters t u) (eqForceAt j₅ j₄ j₃ j₀ j₁ j₂)
      (frame γ p) (p ∷ Source.⟦ t ⟧ γ ∷ Source.⟦ u ⟧ γ ∷ z ∷ R ∷ B ∷ []) (atomic-fits t u γ p)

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
      Forces : ∀ {n} → Formula K n → Vec S n → S → Ω♯ (ℓ-suc ℓ)
      Forces (t ∈̇ u) γ p = MemForce B R z p (Source.⟦ t ⟧ γ) (Source.⟦ u ⟧ γ)
      Forces (t ≐ u) γ p = EqForce B R z p (Source.⟦ t ⟧ γ) (Source.⟦ u ⟧ γ)
      Forces (φ ∧̇ ψ) γ p = Forces φ γ p ∧̃ Forces ψ γ p
      Forces (φ ∨̇ ψ) γ p = Neg (λ q → Neg (Forces φ γ) q ∧̃ Neg (Forces ψ γ) q) p
      Forces (φ ⇒̇ ψ) γ p = Imp (Forces φ γ) (Forces ψ γ) p
      Forces ⊥̇ γ p = ⊥̃
      Forces (∃̇ φ) γ p = Neg (λ q → All (λ x → Neg (Forces φ (x ∷ γ)) q)) p
      Forces (∀̇ φ) γ p = All (λ x → Forces φ (x ∷ γ) p)
      Forces (∀̇∈ t φ) γ p =
        All (λ x → Imp (λ q → MemForce B R z q x (Source.⟦ weaken t ⟧ (x ∷ γ))) (Forces φ (x ∷ γ)) p)
      Forces (∃̇∈ t φ) γ p = Neg (λ q → All (λ x →
        Neg (λ r → MemForce B R z r x (Source.⟦ weaken t ⟧ (x ∷ γ)) ∧̃ Forces φ (x ∷ γ) r) q)) p

    opaque
      unfolding Forces

      mem-reading : ∀ {n} (t u : Term K n) (γ : Vec S n) (p : S)
        → Forces (t ∈̇ u) γ p ≡ MemForce B R z p (Source.⟦ t ⟧ γ) (Source.⟦ u ⟧ γ)
      mem-reading t u γ p = refl

      eq-reading : ∀ {n} (t u : Term K n) (γ : Vec S n) (p : S)
        → Forces (t ≐ u) γ p ≡ EqForce B R z p (Source.⟦ t ⟧ γ) (Source.⟦ u ⟧ γ)
      eq-reading t u γ p = refl

      conjunction-reading : ∀ {n} (φ ψ : Formula K n) (γ : Vec S n) (p : S)
        → Forces (φ ∧̇ ψ) γ p ≡ (Forces φ γ p ∧̃ Forces ψ γ p)
      conjunction-reading φ ψ γ p = refl

      disjunction-reading : ∀ {n} (φ ψ : Formula K n) (γ : Vec S n) (p : S)
        → Forces (φ ∨̇ ψ) γ p ≡ Neg (λ q → Neg (Forces φ γ) q ∧̃ Neg (Forces ψ γ) q) p
      disjunction-reading φ ψ γ p = refl

      implication-reading : ∀ {n} (φ ψ : Formula K n) (γ : Vec S n) (p : S)
        → Forces (φ ⇒̇ ψ) γ p ≡ Imp (Forces φ γ) (Forces ψ γ) p
      implication-reading φ ψ γ p = refl

      negative-reading : ∀ {n} (φ : Formula K n) (γ : Vec S n) (p : S) → Forces (¬̇ φ) γ p ≡ Neg (Forces φ γ) p
      negative-reading φ γ p = refl

      falsity-reading : ∀ {n} (γ : Vec S n) (p : S) → Forces ⊥̇ γ p ≡ ⊥̃
      falsity-reading γ p = refl

      universal-reading : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) (p : S)
        → Forces (∀̇ φ) γ p ≡ All (λ x → Forces φ (x ∷ γ) p)
      universal-reading φ γ p = refl

      existential-reading : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) (p : S)
        → Forces (∃̇ φ) γ p ≡ Neg (λ q → All (λ x → Neg (Forces φ (x ∷ γ)) q)) p
      existential-reading φ γ p = refl

      existential-duality : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) (p : S)
        → Forces (∃̇ φ) γ p ≡ Forces (¬̇ (∀̇ (¬̇ φ))) γ p
      existential-duality φ γ p = refl

      bounded-universal-reading : ∀ {n} (t : Term K n) (φ : Formula K (suc n)) (γ : Vec S n) (p : S)
        → Forces (∀̇∈ t φ) γ p ≡ Forces (∀̇ ((var zero ∈̇ weaken t) ⇒̇ φ)) γ p
      bounded-universal-reading t φ γ p = refl

      bounded-existential-reading : ∀ {n} (t : Term K n) (φ : Formula K (suc n)) (γ : Vec S n) (p : S)
        → Forces (∃̇∈ t φ) γ p ≡ Forces (∃̇ ((var zero ∈̇ weaken t) ∧̇ φ)) γ p
      bounded-existential-reading t φ γ p = refl

      code-reading : ∀ {n} (φ : Formula K n) (γ : Vec S n) (p : S) → Code (forceCode φ) γ p ≡ Forces φ γ p
      code-reading (t ∈̇ u) γ p = code-mem-reading t u γ p
      code-reading (t ≐ u) γ p = code-eq-reading t u γ p
      code-reading (φ ∧̇ ψ) γ p = cong₂ _∧̃_ (code-reading φ γ p) (code-reading ψ γ p)
      code-reading (φ ∨̇ ψ) γ = neg-reading (negCode (forceCode φ) ∧̇ negCode (forceCode ψ)) γ _ λ q →
        cong₂ _∧̃_ (neg-reading (forceCode φ) γ _ (code-reading φ γ) q) (neg-reading (forceCode ψ) γ _ (code-reading ψ γ) q)
      code-reading (φ ⇒̇ ψ) γ = imp-reading (forceCode φ) (forceCode ψ) γ _ _ (code-reading φ γ) (code-reading ψ γ)
      code-reading ⊥̇ γ p = refl
      code-reading (∃̇ φ) γ = neg-reading (allCode (negCode (forceCode φ))) γ _
        (all-reading (negCode (forceCode φ)) γ _ λ x → neg-reading (forceCode φ) (x ∷ γ) _ (code-reading φ (x ∷ γ)))
      code-reading (∀̇ φ) γ = all-reading (forceCode φ) γ _ λ x → code-reading φ (x ∷ γ)
      code-reading (∀̇∈ t φ) γ = all-reading (impCode (memCode (var zero) (weaken t)) (forceCode φ)) γ _ λ x →
        imp-reading (memCode (var zero) (weaken t)) (forceCode φ) (x ∷ γ) _ _
          (code-mem-reading (var zero) (weaken t) (x ∷ γ)) (code-reading φ (x ∷ γ))
      code-reading (∃̇∈ t φ) γ = neg-reading (allCode (negCode (memCode (var zero) (weaken t) ∧̇ forceCode φ))) γ _
        (all-reading (negCode (memCode (var zero) (weaken t) ∧̇ forceCode φ)) γ _ λ x →
          neg-reading (memCode (var zero) (weaken t) ∧̇ forceCode φ) (x ∷ γ) _ λ r →
            cong₂ _∧̃_ (code-mem-reading (var zero) (weaken t) (x ∷ γ) r) (code-reading φ (x ∷ γ) r))

      forces-sub : ∀ {n m} (σ : Subst {K = K} n m) (φ : Formula K n) (γ : Vec S m) (δ : Vec S n)
        → ((i : Fin n) → Source.⟦ σ i ⟧ γ ≡ lookup i δ) → (p : S) → Forces (φ ⟪ σ ⟫) γ p ≡ Forces φ δ p
      forces-sub = go′
        where
        tm : ∀ {n m} (σ : Subst n m) (γ : Vec S m) (δ : Vec S n) → ((i : Fin n) → Source.⟦ σ i ⟧ γ ≡ lookup i δ)
           → (t : Term K n) → Source.⟦ t ⟨ σ ⟩ₜ ⟧ γ ≡ Source.⟦ t ⟧ δ
        tm σ γ δ h (con c) = refl
        tm σ γ δ h (var i) = h i
        wk : ∀ {n} (t : Term K n) (x : S) (γ : Vec S n) → Source.⟦ wkₜ t ⟧ (x ∷ γ) ≡ Source.⟦ t ⟧ γ
        wk (con c) x γ = refl
        wk (var i) x γ = refl
        up : ∀ {n m} (σ : Subst n m) (γ : Vec S m) (δ : Vec S n) → ((i : Fin n) → Source.⟦ σ i ⟧ γ ≡ lookup i δ)
             → (x : S) (i : Fin (suc n)) → Source.⟦ ⇑ σ i ⟧ (x ∷ γ) ≡ lookup i (x ∷ δ)
        up σ γ δ h x zero = refl
        up σ γ δ h x (suc i) = wk (σ i) x γ ∙ h i
        bt : ∀ {n m} (σ : Subst n m) (γ : Vec S m) (δ : Vec S n) → ((i : Fin n) → Source.⟦ σ i ⟧ γ ≡ lookup i δ)
           → (t : Term K n) (x : S) → Source.⟦ weaken (t ⟨ σ ⟩ₜ) ⟧ (x ∷ γ) ≡ Source.⟦ weaken t ⟧ (x ∷ δ)
        bt σ γ δ h t x = wk (t ⟨ σ ⟩ₜ) x γ ∙ tm σ γ δ h t ∙ sym (wk t x δ)
        go′ : ∀ {n m} (σ : Subst n m) (φ : Formula K n) (γ : Vec S m) (δ : Vec S n)
            → ((i : Fin n) → Source.⟦ σ i ⟧ γ ≡ lookup i δ) → (p : S) → Forces (φ ⟪ σ ⟫) γ p ≡ Forces φ δ p
        go′ σ (t ∈̇ u) γ δ h p = cong₂ (MemForce B R z p) (tm σ γ δ h t) (tm σ γ δ h u)
        go′ σ (t ≐ u) γ δ h p = cong₂ (EqForce B R z p) (tm σ γ δ h t) (tm σ γ δ h u)
        go′ σ (φ ∧̇ ψ) γ δ h p = cong₂ _∧̃_ (go′ σ φ γ δ h p) (go′ σ ψ γ δ h p)
        go′ σ (φ ∨̇ ψ) γ δ h p = cong₂ (λ (F G : S → Ω♯ (ℓ-suc ℓ)) → Neg (λ q → Neg F q ∧̃ Neg G q) p)
          (funExt (go′ σ φ γ δ h)) (funExt (go′ σ ψ γ δ h))
        go′ σ (φ ⇒̇ ψ) γ δ h p = cong₂ (λ (F G : S → Ω♯ (ℓ-suc ℓ)) → Imp F G p) (funExt (go′ σ φ γ δ h)) (funExt (go′ σ ψ γ δ h))
        go′ σ ⊥̇ γ δ h p = refl
        go′ σ (∃̇ φ) γ δ h p = cong (λ (F : S → S → Ω♯ (ℓ-suc ℓ)) → Neg (λ q → All (λ x → Neg (F x) q)) p)
          (funExt λ x → funExt (go′ (⇑ σ) φ (x ∷ γ) (x ∷ δ) (up σ γ δ h x)))
        go′ σ (∀̇ φ) γ δ h p = cong All (funExt λ x → go′ (⇑ σ) φ (x ∷ γ) (x ∷ δ) (up σ γ δ h x) p)
        go′ σ (∀̇∈ t φ) γ δ h p = cong₂ (λ (M : S → S) (F : S → S → Ω♯ (ℓ-suc ℓ)) → All (λ x → Imp (λ q → MemForce B R z q x (M x)) (F x) p))
          (funExt (bt σ γ δ h t)) (funExt λ x → funExt (go′ (⇑ σ) φ (x ∷ γ) (x ∷ δ) (up σ γ δ h x)))
        go′ σ (∃̇∈ t φ) γ δ h p = cong₂ (λ (M : S → S) (F : S → S → Ω♯ (ℓ-suc ℓ)) → Neg (λ q → All (λ x → Neg (λ r → MemForce B R z r x (M x) ∧̃ F x r) q)) p)
          (funExt (bt σ γ δ h t)) (funExt λ x → funExt (go′ (⇑ σ) φ (x ∷ γ) (x ∷ δ) (up σ γ δ h x)))

    code-forces : ∀ {n} (φ ψ : Formula K n) → forceCode φ ≡ forceCode ψ → (γ : Vec S n) (p : S)
      → Forces φ γ p ≡ Forces ψ γ p
    code-forces φ ψ same γ p = sym (code-reading φ γ p) ∙ cong (λ C → Code C γ p) same ∙ code-reading ψ γ p

    defined-forces : ∀ {n} (φ : Formula K n) (γ : Vec S n) → Defined (Forces φ γ)
    defined-forces φ γ = from-reading (Forces φ γ) (unary (forceCode φ) (z ∷ R ∷ B ∷ γ))
      (λ p → unary-reading (forceCode φ) (z ∷ R ∷ B ∷ γ) p ∙ code-reading φ γ p)

    forces-rename : ∀ {n m} (ρ : Fin n → Fin m) (φ : Formula K n) (γ : Vec S m) (δ : Vec S n)
      → ((i : Fin n) → lookup (ρ i) γ ≡ lookup i δ) → (p : S) → Forces (renameFo ρ φ) γ p ≡ Forces φ δ p
    forces-rename ρ = forces-sub (ren ρ)

  empty-constants : ∀ {n} (ι ι' : ⊥₀ → S) (φ : Formula ⊥₀ n) (γ : Vec S n) (p : S)
    → WithConstants.Forces ⊥₀ ι φ γ p ≡ WithConstants.Forces ⊥₀ ι' φ γ p
  empty-constants ι ι' φ γ p = cong (λ κ → WithConstants.Forces ⊥₀ κ φ γ p) (funExt ⊥₀-elim)
