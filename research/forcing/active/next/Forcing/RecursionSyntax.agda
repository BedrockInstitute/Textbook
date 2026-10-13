{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.RecursionSyntax {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; Term; var; _∈̇_; _≐_; _∧̇_; _⇒̇_; ∃̇_; ∀̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt; kPairAt; instantiate; instantiate-reading )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Result : Formula S 3 → S → S → S → Ω♯ (ℓ-suc ℓ)
Result φ F x t = (t ∷ x ∷ F ∷ []) ⊨ φ

Coverage : S → S → Ω♯ (ℓ-suc ℓ)
Coverage F A = ∀̃[ y ∶ S ] (y ∈ˢ A) ⇒̃ (∃̄[ s ∶ S ] Entry y s F)

membership : Formula S 2
membership = var zero ∈̇ var (suc zero)

module WithRelation (ρ : Formula S 2) where

  Before : S → S → Ω♯ (ℓ-suc ℓ)
  Before y x = (y ∷ x ∷ []) ⊨ ρ

  private
    coordinates : ∀ {n} → Fin n → Fin n → Fin 2 → Term S n
    coordinates y x zero = var y
    coordinates y x (suc zero) = var x

  beforeAt : ∀ {n} → Fin n → Fin n → Formula S n
  beforeAt y x = instantiate (coordinates y x) ρ

  before-reading : ∀ {n} (y x : Fin n) (γ : Vec S n)
    → (γ ⊨ beforeAt y x) ≡ Before (lookup y γ) (lookup x γ)
  before-reading y x γ = instantiate-reading (coordinates y x) ρ γ
    (lookup y γ ∷ lookup x γ ∷ [])
    (λ { zero → refl ; (suc zero) → refl })

  Domain : S → S → Ω♯ (ℓ-suc ℓ)
  Domain F x = ∀̃[ y ∶ S ] Before y x ⇒̃ (∃̄[ s ∶ S ] Entry y s F)

  Step : Formula S 3 → S → S → S → Ω♯ (ℓ-suc ℓ)
  Step φ F x t = Domain F x ∧̃ Result φ F x t

  Graph : S → Formula S 3 → S → Ω♯ (ℓ-suc ℓ)
  Graph D φ F = (∀̃[ p ∶ S ] (p ∈ˢ F) ⇒̃
    (∃̄[ x ∶ S ] ∃̄[ t ∶ S ] (x ∈ˢ D) ∧̃ KPair p x t))
    ∧̃ (∀̃[ x ∶ S ] ∀̃[ t ∶ S ] Entry x t F ⇒̃ Step φ F x t)

  Check : S → Formula S 3 → S → S → Ω♯ (ℓ-suc ℓ)
  Check D φ x t = ∃̄[ F ∶ S ] Graph D φ F ∧̃ Entry x t F

  Compatible : S → S → S → Ω♯ (ℓ-suc ℓ)
  Compatible F G x = ∀̃[ y ∶ S ] (Before y x) ⇒̃
    (∀̃[ s ∶ S ] ∀̃[ t ∶ S ] (Entry y s F ∧̃ Entry y t G) ⇒̃ (s ≈ˢ t))

  record Operator (D : S) (φ : Formula S 3) : Type (ℓ-suc ℓ) where
    field
      total : (F x : S) → ⟨ x ∈ˢ D ⟩♯ → ⟨ Domain F x ⟩♯ → ⟨ ∃̄[ t ∶ S ] Result φ F x t ⟩♯
      relocate : (F G x t : S) → ⟨ x ∈ˢ D ⟩♯ → ⟨ Domain F x ⟩♯ → ⟨ Domain G x ⟩♯
        → ⟨ Compatible F G x ⟩♯ → ⟨ Result φ F x t ⟩♯ → ⟨ Result φ G x t ⟩♯
      functional : (F x s t : S) → ⟨ x ∈ˢ D ⟩♯ → ⟨ Domain F x ⟩♯
        → ⟨ Result φ F x s ⟩♯ → ⟨ Result φ F x t ⟩♯ → ⟨ s ≈ˢ t ⟩♯

  domainAt : ∀ {n} → Fin n → Fin n → Formula S n
  domainAt F x = ∀̇ (beforeAt zero (suc x) ⇒̇ (∃̇ (entryAt (suc zero) zero (suc (suc F)))))

  domain-reading : ∀ {n} (F x : Fin n) (γ : Vec S n)
    → (γ ⊨ domainAt F x) ≡ Domain (lookup F γ) (lookup x γ)
  domain-reading F x γ = cong (λ P → ∀̃[ y ∶ S ] P y)
    (funExt (λ y → cong (_⇒̃ (∃̄[ s ∶ S ] Entry y s (lookup F γ)))
      (before-reading zero (suc x) (y ∷ γ))))

  private
    positions : ∀ {n} → Fin n → Fin n → Fin n → Fin 3 → Term S n
    positions F x t zero = var t
    positions F x t (suc zero) = var x
    positions F x t (suc (suc zero)) = var F

  resultAt : ∀ {n} → Formula S 3 → Fin n → Fin n → Fin n → Formula S n
  resultAt φ F x t = instantiate (positions F x t) φ

  result-reading : ∀ {n} (φ : Formula S 3) (F x t : Fin n) (γ : Vec S n)
    → (γ ⊨ resultAt φ F x t) ≡ Result φ (lookup F γ) (lookup x γ) (lookup t γ)
  result-reading φ F x t γ = instantiate-reading (positions F x t) φ γ
    (lookup t γ ∷ lookup x γ ∷ lookup F γ ∷ [])
    (λ { zero → refl ; (suc zero) → refl ; (suc (suc zero)) → refl })

  stepAt : ∀ {n} → Formula S 3 → Fin n → Fin n → Fin n → Formula S n
  stepAt φ F x t = domainAt F x ∧̇ resultAt φ F x t

  step-reading : ∀ {n} (φ : Formula S 3) (F x t : Fin n) (γ : Vec S n)
    → (γ ⊨ stepAt φ F x t) ≡ Step φ (lookup F γ) (lookup x γ) (lookup t γ)
  step-reading φ F x t γ = cong₂ _∧̃_ (domain-reading F x γ) (result-reading φ F x t γ)

  graphAt : ∀ {n} → Fin n → Formula S 3 → Fin n → Formula S n
  graphAt D φ F = (∀̇∈ (var F) (∃̇ (∃̇
    ((var (suc zero) ∈̇ var (suc (suc (suc D)))) ∧̇ kPairAt (suc (suc zero)) (suc zero) zero))))
    ∧̇ (∀̇ (∀̇ (entryAt (suc zero) zero (suc (suc F))
      ⇒̇ stepAt φ (suc (suc F)) (suc zero) zero)))

  graph-reading : ∀ {n} (D : Fin n) (φ : Formula S 3) (F : Fin n) (γ : Vec S n)
    → (γ ⊨ graphAt D φ F) ≡ Graph (lookup D γ) φ (lookup F γ)
  graph-reading D φ F γ = cong ((∀̃[ p ∶ S ] (p ∈ˢ lookup F γ) ⇒̃
    (∃̄[ x ∶ S ] ∃̄[ t ∶ S ] (x ∈ˢ lookup D γ) ∧̃ KPair p x t)) ∧̃_)
    (cong (λ P → ∀̃[ x ∶ S ] ∀̃[ t ∶ S ] P x t)
    (funExt (λ x → funExt (λ t → cong (Entry x t (lookup F γ) ⇒̃_)
      (step-reading φ (suc (suc F)) (suc zero) zero (t ∷ x ∷ γ))))))

  checkAt : ∀ {n} → Fin n → Formula S 3 → Fin n → Fin n → Formula S n
  checkAt D φ x t = ∃̇ (graphAt (suc D) φ zero ∧̇ entryAt (suc x) (suc t) zero)

  check-reading : ∀ {n} (D : Fin n) (φ : Formula S 3) (x t : Fin n) (γ : Vec S n)
    → (γ ⊨ checkAt D φ x t) ≡ Check (lookup D γ) φ (lookup x γ) (lookup t γ)
  check-reading D φ x t γ = cong (λ P → ∃̄[ F ∶ S ] P F)
    (funExt (λ F → cong (_∧̃ Entry (lookup x γ) (lookup t γ) F)
      (graph-reading (suc D) φ zero (F ∷ γ))))

  Unique : S → Formula S 3 → S → Ω♯ (ℓ-suc ℓ)
  Unique D φ x = ∀̃[ s ∶ S ] ∀̃[ t ∶ S ] (Check D φ x s ∧̃ Check D φ x t) ⇒̃ (s ≈ˢ t)

  uniqueAt : ∀ {n} → Fin n → Formula S 3 → Fin n → Formula S n
  uniqueAt D φ x = ∀̇ (∀̇
    ((checkAt (suc (suc D)) φ (suc (suc x)) (suc zero)
      ∧̇ checkAt (suc (suc D)) φ (suc (suc x)) zero) ⇒̇ (var (suc zero) ≐ var zero)))

  unique-reading : ∀ {n} (D : Fin n) (φ : Formula S 3) (x : Fin n) (γ : Vec S n)
    → (γ ⊨ uniqueAt D φ x) ≡ Unique (lookup D γ) φ (lookup x γ)
  unique-reading D φ x γ = cong (λ P → ∀̃[ s ∶ S ] ∀̃[ t ∶ S ] P s t)
    (funExt (λ s → funExt (λ t → cong (_⇒̃ (s ≈ˢ t))
      (cong₂ _∧̃_ (check-reading (suc (suc D)) φ (suc (suc x)) (suc zero) (t ∷ s ∷ γ))
        (check-reading (suc (suc D)) φ (suc (suc x)) zero (t ∷ s ∷ γ))))))

  existsAt : ∀ {n} → Fin n → Formula S 3 → Fin n → Formula S n
  existsAt D φ x = ∃̇ (checkAt (suc D) φ (suc x) zero)

  exists-reading : ∀ {n} (D : Fin n) (φ : Formula S 3) (x : Fin n) (γ : Vec S n)
    → (γ ⊨ existsAt D φ x) ≡ (∃̄[ t ∶ S ] Check (lookup D γ) φ (lookup x γ) t)
  exists-reading D φ x γ = cong (λ P → ∃̄[ t ∶ S ] P t)
    (funExt (λ t → check-reading (suc D) φ (suc x) zero (t ∷ γ)))

open WithRelation membership public
