{-# OPTIONS --cubical --safe --guardedness #-}

module Forcing.Doctrine.Frame where

open import Base.Prelude
  hiding ( ⟨_⟩; ⟨_⟩isProp; ⊤; ⊥; _∧_; _∨_; _⇒_; ¬_
         ; ∀[]-syntax; ∀[∶]-syntax; ∃[]-syntax; ∃[∶]-syntax )
open import FOL.Syntax using ( Term; con; var )
open import FOL.Hyperdoctrine using ( Subst; _⟨_⟩ₜ; wkₜ; wk; ⇑ )
open import Cubical.Data.Unit using ( Unit; tt; isPropUnit; Unit* )

private variable ℓN ℓK : Level ; n m : ℕ

module _ {N : Type ℓN} {K : Type ℓK} (ι : K → N) where

  Env : ℕ → Type ℓN
  Env n = Fin n → N

  cons : N → Env n → Env (suc n)
  cons x ρ zero = x
  cons x ρ (suc i) = ρ i

  term : Term K n → Env n → N
  term (con c) ρ = ι c
  term (var i) ρ = ρ i

  env : Subst {K = K} n m → Env m → Env n
  env σ ρ i = term (σ i) ρ

  ev-sub : (t : Term K n) (σ : Subst n m) (ρ : Env m) → term (t ⟨ σ ⟩ₜ) ρ ≡ term t (env σ ρ)
  ev-sub (con c) σ ρ = refl
  ev-sub (var i) σ ρ = refl

  ev-wk : (t : Term K n) (x : N) (ρ : Env n) → term (wkₜ t) (cons x ρ) ≡ term t ρ
  ev-wk (con c) x ρ = refl
  ev-wk (var i) x ρ = refl

  env-⇑ : (σ : Subst n m) (x : N) (ρ : Env m) → env (⇑ σ) (cons x ρ) ≡ cons x (env σ ρ)
  env-⇑ σ x ρ = funExt λ { zero → refl ; (suc i) → ev-wk (σ i) x ρ }

  env-wk : (ρ : Env (suc n)) → cons (ρ zero) (env wk ρ) ≡ ρ
  env-wk ρ = funExt λ { zero → refl ; (suc i) → refl }

record NegLogic (ℓΩ ℓT ℓX : Level) : Type (ℓ-suc (ℓ-max ℓΩ (ℓ-max ℓT ℓX))) where
  field
    Ω         : Type ℓΩ
    isSetΩ    : isSet Ω
    ⟨_⟩       : Ω → Type ℓT
    ⟨_⟩isProp : (a : Ω) → isProp ⟨ a ⟩
    Ω-ext     : {a b : Ω} → (⟨ a ⟩ → ⟨ b ⟩) → (⟨ b ⟩ → ⟨ a ⟩) → a ≡ b
    ⊤ ⊥       : Ω
    _∧_ _⇒_   : Ω → Ω → Ω
    ⊤-in      : ⟨ ⊤ ⟩
    ⊥-out     : ⟨ ⊥ ⟩ → ⊥₀
    ∧-in      : {a b : Ω} → ⟨ a ⟩ → ⟨ b ⟩ → ⟨ a ∧ b ⟩
    ∧-fst     : {a b : Ω} → ⟨ a ∧ b ⟩ → ⟨ a ⟩
    ∧-snd     : {a b : Ω} → ⟨ a ∧ b ⟩ → ⟨ b ⟩
    ⇒-intro   : {a b : Ω} → (⟨ a ⟩ → ⟨ b ⟩) → ⟨ a ⇒ b ⟩
    ⇒-elim    : {a b : Ω} → ⟨ a ⇒ b ⟩ → ⟨ a ⟩ → ⟨ b ⟩
    Π         : {X : Type ℓX} → (X → Ω) → Ω
    Π-intro   : {X : Type ℓX} {f : X → Ω} → ((x : X) → ⟨ f x ⟩) → ⟨ Π f ⟩
    Π-elim    : {X : Type ℓX} {f : X → Ω} → ⟨ Π f ⟩ → (x : X) → ⟨ f x ⟩

module _ {ℓΩ ℓT ℓX : Level} (L : NegLogic ℓΩ ℓT ℓX) where
  open NegLogic L

  record Site : Type (ℓ-max (ℓ-suc ℓX) (ℓ-max ℓΩ ℓT)) where
    field
      C           : Type ℓX
      Below       : C → C → Ω
      below-trans : {p q r : C} → ⟨ Below r q ⟩ → ⟨ Below q p ⟩ → ⟨ Below r p ⟩
      below-refl  : {p q : C} → ⟨ Below q p ⟩ → ⟨ Below q q ⟩
      N           : Type ℓX
      memF eqF    : N → N → C → Ω

  record Frame (𝔖 : Site) {ℓK : Level} (K : Type ℓK) (ι : K → Site.N 𝔖) (ℓA : Level)
    : Type (ℓ-max (ℓ-max (ℓ-max ℓX ℓΩ) ℓT) (ℓ-max ℓK (ℓ-suc ℓA))) where
    open Site 𝔖
    field
      Adm         : {n : ℕ} → (Env ι n → C → Ω) → Type ℓA
      isPropAdm   : {n : ℕ} (a : Env ι n → C → Ω) → isProp (Adm a)
      adm-⊤       : {n : ℕ} → Adm {n} (λ _ _ → ⊤)
      adm-neg     : {n : ℕ} {a : Env ι n → C → Ω} → Adm a
                  → Adm (λ ρ p → Π (λ q → Below q p ⇒ (a ρ q ⇒ ⊥)))
      adm-∧       : {n : ℕ} {a b : Env ι n → C → Ω} → Adm a → Adm b → Adm (λ ρ p → a ρ p ∧ b ρ p)
      adm-⇒       : {n : ℕ} {a b : Env ι n → C → Ω} → Adm a → Adm b
                  → Adm (λ ρ p → Π (λ q → Below q p ⇒ (a ρ q ⇒ b ρ q)))
      adm-∀       : {n : ℕ} {a : Env ι (suc n) → C → Ω} → Adm a
                  → Adm (λ ρ p → Π (λ x → a (cons ι x ρ) p))
      adm-sub     : {n m : ℕ} {a : Env ι n → C → Ω} → Adm a → (σ : Subst {K = K} n m)
                  → Adm (λ ρ → a (env ι σ ρ))
      adm-∈       : Adm {2} (λ ρ → memF (ρ zero) (ρ (suc zero)))
      adm-≈       : Adm {2} (λ ρ → eqF (ρ zero) (ρ (suc zero)))

  record Filter {C : Type ℓX} (Below : C → C → Ω) : Type (ℓ-max (ℓ-suc ℓX) (ℓ-max ℓΩ ℓT)) where
    field
      G     : C → Ω
      G-pos : {p : C} → ⟨ G p ⟩ → ⟨ Below p p ⟩
      G-inh : ((p : C) → ⟨ G p ⟩ → ⊥₀) → ⊥₀
      G-dir : {p q : C} → ⟨ G p ⟩ → ⟨ G q ⟩
            → ((r : C) → ⟨ G r ⟩ → ⟨ Below r p ⟩ → ⟨ Below r q ⟩ → ⊥₀) → ⊥₀

    Gt : (C → Ω) → Ω
    Gt f = Π (λ p → G p ⇒ (f p ⇒ ⊥)) ⇒ ⊥

    gt-in : {f : C → Ω} → (((p : C) → ⟨ G p ⟩ → ⟨ f p ⟩ → ⊥₀) → ⊥₀) → ⟨ Gt f ⟩
    gt-in h = ⇒-intro λ x → ⊥₀-rec (h λ p g y → ⊥-out (⇒-elim (⇒-elim (Π-elim x p) g) y))

    gt-out : {f : C → Ω} → ⟨ Gt f ⟩ → ((p : C) → ⟨ G p ⟩ → ⟨ f p ⟩ → ⊥₀) → ⊥₀
    gt-out t h = ⊥-out (⇒-elim t (Π-intro λ p → ⇒-intro λ g → ⇒-intro λ y → ⊥₀-rec (h p g y)))

  oneSite : (N : Type ℓX) (memT eqT : N → N → Ω) → Site
  oneSite N memT eqT = record
    { C = Unit* ; Below = λ _ _ → ⊤ ; below-trans = λ _ _ → ⊤-in ; below-refl = λ _ → ⊤-in
    ; N = N ; memF = λ x y _ → memT x y ; eqF = λ x y _ → eqT x y }

  oneFrame : (N : Type ℓX) {K : Type ℓK} (ι : K → N) (memT eqT : N → N → Ω) → Frame (oneSite N memT eqT) K ι ℓ-zero
  oneFrame N ι memT eqT = record
    { Adm = λ _ → Unit ; isPropAdm = λ _ → isPropUnit ; adm-⊤ = tt ; adm-neg = λ _ → tt
    ; adm-∧ = λ _ _ → tt ; adm-⇒ = λ _ _ → tt ; adm-∀ = λ _ → tt ; adm-sub = λ _ _ → tt
    ; adm-∈ = tt ; adm-≈ = tt }
