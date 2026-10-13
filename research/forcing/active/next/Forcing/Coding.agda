{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Coding {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import FOL.Syntax
  using ( Term; con; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇
        ; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.LevyHierarchy
  using ( Δ₀; checkΔ₀; δ-∈; δ-≐; δ-∧; δ-∨; δ-⇒; δ-⊥; δ-∀∈; δ-∃∈ )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_; ⟦_⟧ )

singletonAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Formula K n
singletonAt w u = (var u ∈̇ var w)
  ∧̇ (∀̇∈ (var w) (var zero ≐ var (suc u)))

Singleton : S → S → Ω♯ (ℓ-suc ℓ)
Singleton w u = (u ∈ˢ w) ∧̃ (∀̃[ x ∶ S ] (x ∈ˢ w) ⇒̃ (x ≈ˢ u))

singleton-reading : ∀ {n} (w u : Fin n) (γ : Vec S n)
  → (γ ⊨ singletonAt w u) ≡ Singleton (lookup w γ) (lookup u γ)
singleton-reading w u γ = refl

singleton-bounded : ∀ {n} (w u : Fin n) → Δ₀ (singletonAt {K = S} w u)
singleton-bounded w u = checkΔ₀ (singletonAt w u) tt

pairAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Formula K n
pairAt w u v = (var u ∈̇ var w) ∧̇ ((var v ∈̇ var w)
  ∧̇ (∀̇∈ (var w) ((var zero ≐ var (suc u)) ∨̇ (var zero ≐ var (suc v)))))

Pair : S → S → S → Ω♯ (ℓ-suc ℓ)
Pair w u v = (u ∈ˢ w) ∧̃ ((v ∈ˢ w)
  ∧̃ (∀̃[ x ∶ S ] (x ∈ˢ w) ⇒̃ ((x ≈ˢ u) ∨̄ (x ≈ˢ v))))

pair-reading : ∀ {n} (w u v : Fin n) (γ : Vec S n)
  → (γ ⊨ pairAt w u v) ≡ Pair (lookup w γ) (lookup u γ) (lookup v γ)
pair-reading w u v γ = refl

pair-bounded : ∀ {n} (w u v : Fin n) → Δ₀ (pairAt {K = S} w u v)
pair-bounded w u v = checkΔ₀ (pairAt w u v) tt

kPairAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Formula K n
kPairAt q u v = (∃̇∈ (var q) (singletonAt zero (suc u)))
  ∧̇ ((∃̇∈ (var q) (pairAt zero (suc u) (suc v)))
  ∧̇ (∀̇∈ (var q) (singletonAt zero (suc u) ∨̇ pairAt zero (suc u) (suc v))))

KPair : S → S → S → Ω♯ (ℓ-suc ℓ)
KPair q u v = (∃̄[ w ∶ S ] (w ∈ˢ q) ∧̃ Singleton w u)
  ∧̃ ((∃̄[ w ∶ S ] (w ∈ˢ q) ∧̃ Pair w u v)
  ∧̃ (∀̃[ w ∶ S ] (w ∈ˢ q) ⇒̃ (Singleton w u ∨̄ Pair w u v)))

kPair-reading : ∀ {n} (q u v : Fin n) (γ : Vec S n)
  → (γ ⊨ kPairAt q u v) ≡ KPair (lookup q γ) (lookup u γ) (lookup v γ)
kPair-reading q u v γ = refl

kPair-bounded : ∀ {n} (q u v : Fin n) → Δ₀ (kPairAt {K = S} q u v)
kPair-bounded q u v = checkΔ₀ (kPairAt q u v) tt

entryAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Formula K n
entryAt u v r = ∃̇∈ (var r) (kPairAt zero (suc u) (suc v))

Entry : S → S → S → Ω♯ (ℓ-suc ℓ)
Entry u v r = ∃̄[ q ∶ S ] (q ∈ˢ r) ∧̃ KPair q u v

entry-reading : ∀ {n} (u v r : Fin n) (γ : Vec S n)
  → (γ ⊨ entryAt u v r) ≡ Entry (lookup u γ) (lookup v γ) (lookup r γ)
entry-reading u v r γ = refl

entry-bounded : ∀ {n} (u v r : Fin n) → Δ₀ (entryAt {K = S} u v r)
entry-bounded u v r = checkΔ₀ (entryAt u v r) tt

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  open At K ι using () renaming ( _⊨_ to _⊨ᵏ_ )

  singleton-constant-reading : ∀ {n} (w u : Fin n) (γ : Vec S n)
    → (γ ⊨ᵏ singletonAt w u) ≡ Singleton (lookup w γ) (lookup u γ)
  singleton-constant-reading w u γ = refl

  pair-constant-reading : ∀ {n} (w u v : Fin n) (γ : Vec S n)
    → (γ ⊨ᵏ pairAt w u v) ≡ Pair (lookup w γ) (lookup u γ) (lookup v γ)
  pair-constant-reading w u v γ = refl

  kPair-constant-reading : ∀ {n} (q u v : Fin n) (γ : Vec S n)
    → (γ ⊨ᵏ kPairAt q u v) ≡ KPair (lookup q γ) (lookup u γ) (lookup v γ)
  kPair-constant-reading q u v γ = refl

  entry-constant-reading : ∀ {n} (u v r : Fin n) (γ : Vec S n)
    → (γ ⊨ᵏ entryAt u v r) ≡ Entry (lookup u γ) (lookup v γ) (lookup r γ)
  entry-constant-reading u v r γ = refl

wkTerm : ∀ {n} → Term S n → Term S (suc n)
wkTerm (con a) = con a
wkTerm (var i) = var (suc i)

liftSubstitution : ∀ {n m} → (Fin n → Term S m)
  → Fin (suc n) → Term S (suc m)
liftSubstitution σ zero = var zero
liftSubstitution σ (suc i) = wkTerm (σ i)

instantiateTerm : ∀ {n m} → (Fin n → Term S m) → Term S n → Term S m
instantiateTerm σ (con a) = con a
instantiateTerm σ (var i) = σ i

instantiate : ∀ {n m} → (Fin n → Term S m) → Formula S n → Formula S m
instantiate σ (t ∈̇ u) = instantiateTerm σ t ∈̇ instantiateTerm σ u
instantiate σ (t ≐ u) = instantiateTerm σ t ≐ instantiateTerm σ u
instantiate σ (φ ∧̇ ψ) = instantiate σ φ ∧̇ instantiate σ ψ
instantiate σ (φ ∨̇ ψ) = instantiate σ φ ∨̇ instantiate σ ψ
instantiate σ (φ ⇒̇ ψ) = instantiate σ φ ⇒̇ instantiate σ ψ
instantiate σ ⊥̇ = ⊥̇
instantiate σ (∃̇ φ) = ∃̇ instantiate (liftSubstitution σ) φ
instantiate σ (∀̇ φ) = ∀̇ instantiate (liftSubstitution σ) φ
instantiate σ (∀̇∈ t φ) = ∀̇∈ (instantiateTerm σ t) (instantiate (liftSubstitution σ) φ)
instantiate σ (∃̇∈ t φ) = ∃̇∈ (instantiateTerm σ t) (instantiate (liftSubstitution σ) φ)

Fits : ∀ {n m} → (Fin n → Term S m) → Vec S m → Vec S n → Type (ℓ-suc ℓ)
Fits σ γ δ = ∀ i → ⟦ σ i ⟧ γ ≡ lookup i δ

wkTerm-reading : ∀ {n} (t : Term S n) (x : S) (γ : Vec S n)
  → ⟦ wkTerm t ⟧ (x ∷ γ) ≡ ⟦ t ⟧ γ
wkTerm-reading (con a) x γ = refl
wkTerm-reading (var i) x γ = refl

fits-cons : ∀ {n m} {σ : Fin n → Term S m} {γ : Vec S m} {δ : Vec S n}
  (x : S) → Fits σ γ δ → Fits (liftSubstitution σ) (x ∷ γ) (x ∷ δ)
fits-cons x fi zero = refl
fits-cons {σ = σ} {γ = γ} x fi (suc i) = wkTerm-reading (σ i) x γ ∙ fi i

instantiateTerm-reading : ∀ {n m} (σ : Fin n → Term S m) (t : Term S n)
  (γ : Vec S m) (δ : Vec S n) → Fits σ γ δ
  → ⟦ instantiateTerm σ t ⟧ γ ≡ ⟦ t ⟧ δ
instantiateTerm-reading σ (con a) γ δ fi = refl
instantiateTerm-reading σ (var i) γ δ fi = fi i

instantiate-reading : ∀ {n m} (σ : Fin n → Term S m) (φ : Formula S n)
  (γ : Vec S m) (δ : Vec S n) → Fits σ γ δ
  → (γ ⊨ instantiate σ φ) ≡ (δ ⊨ φ)
instantiate-reading σ (t ∈̇ u) γ δ fi =
  cong₂ _∈ˢ_ (instantiateTerm-reading σ t γ δ fi) (instantiateTerm-reading σ u γ δ fi)
instantiate-reading σ (t ≐ u) γ δ fi =
  cong₂ _≈ˢ_ (instantiateTerm-reading σ t γ δ fi) (instantiateTerm-reading σ u γ δ fi)
instantiate-reading σ (φ ∧̇ ψ) γ δ fi =
  cong₂ _∧̃_ (instantiate-reading σ φ γ δ fi) (instantiate-reading σ ψ γ δ fi)
instantiate-reading σ (φ ∨̇ ψ) γ δ fi =
  cong₂ _∨̄_ (instantiate-reading σ φ γ δ fi) (instantiate-reading σ ψ γ δ fi)
instantiate-reading σ (φ ⇒̇ ψ) γ δ fi =
  cong₂ _⇒̃_ (instantiate-reading σ φ γ δ fi) (instantiate-reading σ ψ γ δ fi)
instantiate-reading σ ⊥̇ γ δ fi = refl
instantiate-reading σ (∃̇ φ) γ δ fi = cong (λ P → ∃̄[ x ∶ S ] P x)
  (funExt (λ x → instantiate-reading (liftSubstitution σ) φ
    (x ∷ γ) (x ∷ δ) (fits-cons x fi)))
instantiate-reading σ (∀̇ φ) γ δ fi = cong (λ P → ∀̃[ x ∶ S ] P x)
  (funExt (λ x → instantiate-reading (liftSubstitution σ) φ
    (x ∷ γ) (x ∷ δ) (fits-cons x fi)))
instantiate-reading σ (∀̇∈ t φ) γ δ fi = cong (λ P → ∀̃[ x ∶ S ] P x)
  (funExt (λ x → cong₂ _⇒̃_
    (cong (x ∈ˢ_) (instantiateTerm-reading σ t γ δ fi))
    (instantiate-reading (liftSubstitution σ) φ (x ∷ γ) (x ∷ δ) (fits-cons x fi))))
instantiate-reading σ (∃̇∈ t φ) γ δ fi = cong (λ P → ∃̄[ x ∶ S ] P x)
  (funExt (λ x → cong₂ _∧̃_
    (cong (x ∈ˢ_) (instantiateTerm-reading σ t γ δ fi))
    (instantiate-reading (liftSubstitution σ) φ (x ∷ γ) (x ∷ δ) (fits-cons x fi))))

instantiate-bounded : ∀ {n m} (σ : Fin n → Term S m) {φ : Formula S n}
  → Δ₀ φ → Δ₀ (instantiate σ φ)
instantiate-bounded σ δ-∈ = δ-∈
instantiate-bounded σ δ-≐ = δ-≐
instantiate-bounded σ (δ-∧ d e) = δ-∧ (instantiate-bounded σ d) (instantiate-bounded σ e)
instantiate-bounded σ (δ-∨ d e) = δ-∨ (instantiate-bounded σ d) (instantiate-bounded σ e)
instantiate-bounded σ (δ-⇒ d e) = δ-⇒ (instantiate-bounded σ d) (instantiate-bounded σ e)
instantiate-bounded σ δ-⊥ = δ-⊥
instantiate-bounded σ (δ-∀∈ d) = δ-∀∈ (instantiate-bounded (liftSubstitution σ) d)
instantiate-bounded σ (δ-∃∈ d) = δ-∃∈ (instantiate-bounded (liftSubstitution σ) d)

plug : ∀ {n} → Vec S n → Fin (suc n) → Term S 1
plug parameters zero = var zero
plug parameters (suc i) = con (lookup i parameters)

plug-fits : ∀ {n} (parameters : Vec S n) (x : S)
  → Fits (plug parameters) (x ∷ []) (x ∷ parameters)
plug-fits parameters x zero = refl
plug-fits parameters x (suc i) = refl

unary : ∀ {n} → Formula S (suc n) → Vec S n → Formula S 1
unary φ parameters = instantiate (plug parameters) φ

unary-reading : ∀ {n} (φ : Formula S (suc n)) (parameters : Vec S n) (x : S)
  → ((x ∷ []) ⊨ unary φ parameters) ≡ ((x ∷ parameters) ⊨ φ)
unary-reading φ parameters x = instantiate-reading (plug parameters) φ
  (x ∷ []) (x ∷ parameters) (plug-fits parameters x)

plugBinary : ∀ {n} → Vec S n → Fin (2 + n) → Term S 2
plugBinary parameters zero = var zero
plugBinary parameters (suc zero) = var (suc zero)
plugBinary parameters (suc (suc i)) = con (lookup i parameters)

plugBinary-fits : ∀ {n} (parameters : Vec S n) (x y : S)
  → Fits (plugBinary parameters) (x ∷ y ∷ []) (x ∷ y ∷ parameters)
plugBinary-fits parameters x y zero = refl
plugBinary-fits parameters x y (suc zero) = refl
plugBinary-fits parameters x y (suc (suc i)) = refl

binary : ∀ {n} → Formula S (2 + n) → Vec S n → Formula S 2
binary φ parameters = instantiate (plugBinary parameters) φ

binary-reading : ∀ {n} (φ : Formula S (2 + n)) (parameters : Vec S n) (x y : S)
  → ((x ∷ y ∷ []) ⊨ binary φ parameters) ≡ ((x ∷ y ∷ parameters) ⊨ φ)
binary-reading φ parameters x y = instantiate-reading (plugBinary parameters) φ
  (x ∷ y ∷ []) (x ∷ y ∷ parameters) (plugBinary-fits parameters x y)
