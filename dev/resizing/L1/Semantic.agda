{-# OPTIONS --cubical --safe #-}
-- Semantic hyperdoctrines: a truth-value object Ω with quantifiers along the
-- carrier S only (no arbitrary joins), and P n = (Fin n → S) → Ω.
-- Elimination of ∨ and ∃ is only into truth values: this is exactly what
-- the null propositions of V𝔅 provide, and what hProp provides.
module L1.Semantic where

open import Cubical.Foundations.Prelude hiding (_∧_; _∨_)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.FinData using (Fin; zero; suc)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Empty as ⊥₀ using () renaming (⊥ to Empty)

open import Cubical.Data.Vec using (Vec; _∷_; lookup)
open import FOL.Syntax
  using ( Term; con; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import L1.Hyperdoctrine

private variable ℓS ℓK : Level

record TruthValues (S : Type ℓS) (ℓΩ ℓT : Level) : Type (ℓ-max ℓS (ℓ-suc (ℓ-max ℓΩ ℓT))) where
  field
    Ω      : Type ℓΩ
    isSetΩ : isSet Ω
    T      : Ω → Type ℓT
    isPropT : (a : Ω) → isProp (T a)
    Ω-ext  : {a b : Ω} → (T a → T b) → (T b → T a) → a ≡ b
    ⊤ᵗ ⊥ᵗ  : Ω
    _∧ᵗ_ _∨ᵗ_ _⇒ᵗ_ : Ω → Ω → Ω
    ⊤-in   : T ⊤ᵗ
    ⊥-out  : T ⊥ᵗ → Empty
    ∧-in   : {a b : Ω} → T a → T b → T (a ∧ᵗ b)
    ∧-out₁ : {a b : Ω} → T (a ∧ᵗ b) → T a
    ∧-out₂ : {a b : Ω} → T (a ∧ᵗ b) → T b
    ∨-in₁  : {a b : Ω} → T a → T (a ∨ᵗ b)
    ∨-in₂  : {a b : Ω} → T b → T (a ∨ᵗ b)
    ∨-out  : {a b c : Ω} → (T a → T c) → (T b → T c) → T (a ∨ᵗ b) → T c
    ⇒-in   : {a b : Ω} → (T a → T b) → T (a ⇒ᵗ b)
    ⇒-out  : {a b : Ω} → T (a ⇒ᵗ b) → T a → T b
    ∃ᵗ ∀ᵗ  : (S → Ω) → Ω
    ∃-in   : {f : S → Ω} (x : S) → T (f x) → T (∃ᵗ f)
    ∃-out  : {f : S → Ω} {c : Ω} → ((x : S) → T (f x) → T c) → T (∃ᵗ f) → T c
    ∀-in   : {f : S → Ω} → ((x : S) → T (f x)) → T (∀ᵗ f)
    ∀-out  : {f : S → Ω} → T (∀ᵗ f) → (x : S) → T (f x)

  isClassical : Type (ℓ-max ℓΩ ℓT)
  isClassical = (a : Ω) → T (a ∨ᵗ (a ⇒ᵗ ⊥ᵗ))

module Semantic {S : Type ℓS} {ℓΩ ℓT : Level} (TVs : TruthValues S ℓΩ ℓT)
                {K : Type ℓK} (ι : K → S) (_∈ˢ_ _≈ˢ_ : S → S → TruthValues.Ω TVs) where
  open TruthValues TVs

  Env : ℕ → Type ℓS
  Env n = Fin n → S

  cons : {n : ℕ} → S → Env n → Env (suc n)
  cons x ρ zero = x
  cons x ρ (suc i) = ρ i

  ⟦_⟧ₜ : {n : ℕ} → Term K n → Env n → S
  ⟦ con c ⟧ₜ ρ = ι c
  ⟦ var i ⟧ₜ ρ = ρ i

  env : {n m : ℕ} → Subst {K = K} n m → Env m → Env n
  env σ ρ i = ⟦ σ i ⟧ₜ ρ

  private
    ev-sub : {n m : ℕ} (t : Term K n) (σ : Subst n m) (ρ : Env m) → ⟦ t ⟨ σ ⟩ₜ ⟧ₜ ρ ≡ ⟦ t ⟧ₜ (env σ ρ)
    ev-sub (con c) σ ρ = refl
    ev-sub (var i) σ ρ = refl

    ev-wk : {n : ℕ} (t : Term K n) (x : S) (ρ : Env n) → ⟦ wkₜ t ⟧ₜ (cons x ρ) ≡ ⟦ t ⟧ₜ ρ
    ev-wk (con c) x ρ = refl
    ev-wk (var i) x ρ = refl

    env-lift : {n m : ℕ} (σ : Subst n m) (x : S) (ρ : Env m) → env (⇑ σ) (cons x ρ) ≡ cons x (env σ ρ)
    env-lift σ x ρ = funExt λ { zero → refl ; (suc i) → ev-wk (σ i) x ρ }

    env-wk : {n : ℕ} (ρ : Env (suc n)) → cons (ρ zero) (env wk ρ) ≡ ρ
    env-wk ρ = funExt λ { zero → refl ; (suc i) → refl }

    env-wk' : {n : ℕ} (x : S) (ρ : Env n) → env wk (cons x ρ) ≡ ρ
    env-wk' x ρ = refl

  Pr : ℕ → Type (ℓ-max ℓS ℓΩ)
  Pr n = Env n → Ω

  _≤ᵖ_ : {n : ℕ} → Pr n → Pr n → Type (ℓ-max ℓS ℓT)
  p ≤ᵖ q = (ρ : _) → T (p ρ) → T (q ρ)

  ∃ᵖ ∀ᵖ : {n : ℕ} → Pr (suc n) → Pr n
  ∃ᵖ p ρ = ∃ᵗ λ x → p (cons x ρ)
  ∀ᵖ p ρ = ∀ᵗ λ x → p (cons x ρ)

  _[_]ᵖ : {n m : ℕ} → Pr n → Subst n m → Pr m
  (p [ σ ]ᵖ) ρ = p (env σ ρ)

  hyperdoctrine : Hyperdoctrine K (ℓ-max ℓS ℓΩ) (ℓ-max ℓS ℓT)
  hyperdoctrine = record
    { P         = Pr
    ; isSetP    = isSetΠ λ _ → isSetΩ
    ; _≤_       = _≤ᵖ_
    ; isProp≤   = isPropΠ2 λ ρ _ → isPropT _
    ; ≤-refl    = λ ρ x → x
    ; ≤-trans   = λ f g ρ x → g ρ (f ρ x)
    ; ≤-antisym = λ f g → funExt λ ρ → Ω-ext (f ρ) (g ρ)
    ; ⊤         = λ _ → ⊤ᵗ
    ; ⊥         = λ _ → ⊥ᵗ
    ; _∧_       = λ p q ρ → p ρ ∧ᵗ q ρ
    ; _∨_       = λ p q ρ → p ρ ∨ᵗ q ρ
    ; _⇒_       = λ p q ρ → p ρ ⇒ᵗ q ρ
    ; ⊤-max     = λ ρ _ → ⊤-in
    ; ⊥-min     = λ ρ x → ⊥₀.rec (⊥-out x)
    ; ∧-intro   = λ f g ρ x → ∧-in (f ρ x) (g ρ x)
    ; ∧-fst     = λ ρ → ∧-out₁
    ; ∧-snd     = λ ρ → ∧-out₂
    ; ∨-inl     = λ ρ → ∨-in₁
    ; ∨-inr     = λ ρ → ∨-in₂
    ; ∨-elim    = λ f g ρ → ∨-out (f ρ) (g ρ)
    ; ⇒-intro   = λ f ρ c → ⇒-in λ a → f ρ (∧-in c a)
    ; ⇒-elim    = λ ρ x → ⇒-out (∧-out₁ x) (∧-out₂ x)
    ; _[_]      = _[_]ᵖ
    ; []-mono   = λ σ f ρ → f (env σ ρ)
    ; []-id     = λ a → refl
    ; []-comp   = λ a σ τ → funExt λ ρ → cong a (funExt λ i → sym (ev-sub (σ i) τ ρ))
    ; []-⊤      = λ σ → refl
    ; []-⊥      = λ σ → refl
    ; []-∧      = λ a b σ → refl
    ; []-∨      = λ a b σ → refl
    ; []-⇒      = λ a b σ → refl
    ; ∃ᴴ        = ∃ᵖ
    ; ∀ᴴ        = ∀ᵖ
    ; ∃-unit    = λ a ρ x → ∃-in (ρ zero) (subst (λ r → T (a r)) (sym (env-wk ρ)) x)
    ; ∃-elim    = λ {a = a} f ρ → ∃-out λ x h → f (cons x ρ) h
    ; ∀-counit  = λ a ρ h → subst (λ r → T (a r)) (env-wk ρ) (∀-out h (ρ zero))
    ; ∀-intro   = λ f ρ h → ∀-in λ x → f (cons x ρ) h
    ; BC-∃      = λ a σ → funExt λ ρ → cong ∃ᵗ (funExt λ x → cong a (sym (env-lift σ x ρ)))
    ; BC-∀      = λ a σ → funExt λ ρ → cong ∀ᵗ (funExt λ x → cong a (sym (env-lift σ x ρ)))
    ; mem       = λ ρ → ρ zero ∈ˢ ρ (suc zero)
    ; eq        = λ ρ → ρ zero ≈ˢ ρ (suc zero)
    }

  open Hyperdoctrine hyperdoctrine public using (⟦_⟧; isBoolean; Definable)

  boolean : isClassical → isBoolean
  boolean em a ρ _ = em (a ρ)

  -- Bedrock's FormulaPredicate, for an arbitrary host index type A, is a
  -- predicate that factors through the denotation of a formula.
  record FormulaPredicate {ℓA : Level} (A : Type ℓA) (predicate : A → Ω)
      : Type (ℓ-max (ℓ-max ℓA ℓK) (ℓ-max ℓS ℓΩ)) where
    constructor presented
    field
      arity       : ℕ
      formula     : Formula K arity
      environment : A → Env arity
      reading     : (a : A) → predicate a ≡ ⟦ formula ⟧ (environment a)

  -- Every definable predicate on S^n is a formula predicate on Env n.
  definable→fp : {n : ℕ} {p : Pr n} → Definable p → FormulaPredicate (Env n) p
  definable→fp {n} (φ , e) = presented n φ (λ ρ → ρ) λ ρ → sym (funExt⁻ e ρ)

  ----------------------------------------------------------------------
  -- Bedrock-shaped satisfaction over Vec environments, and its agreement
  -- with the hyperdoctrine denotation (proved once for all instances).

  look : {n : ℕ} → Vec S n → Env n
  look γ i = lookup i γ

  ⟦_⟧ᵥ : {n : ℕ} → Term K n → Vec S n → S
  ⟦ con c ⟧ᵥ γ = ι c
  ⟦ var i ⟧ᵥ γ = lookup i γ

  infix 4 _⊨ᵥ_
  _⊨ᵥ_ : {n : ℕ} → Vec S n → Formula K n → Ω
  γ ⊨ᵥ t ∈̇ u = ⟦ t ⟧ᵥ γ ∈ˢ ⟦ u ⟧ᵥ γ
  γ ⊨ᵥ t ≐ u = ⟦ t ⟧ᵥ γ ≈ˢ ⟦ u ⟧ᵥ γ
  γ ⊨ᵥ φ ∧̇ ψ = (γ ⊨ᵥ φ) ∧ᵗ (γ ⊨ᵥ ψ)
  γ ⊨ᵥ φ ∨̇ ψ = (γ ⊨ᵥ φ) ∨ᵗ (γ ⊨ᵥ ψ)
  γ ⊨ᵥ φ ⇒̇ ψ = (γ ⊨ᵥ φ) ⇒ᵗ (γ ⊨ᵥ ψ)
  γ ⊨ᵥ ⊥̇ = ⊥ᵗ
  γ ⊨ᵥ ∃̇ φ = ∃ᵗ λ x → x ∷ γ ⊨ᵥ φ
  γ ⊨ᵥ ∀̇ φ = ∀ᵗ λ x → x ∷ γ ⊨ᵥ φ
  γ ⊨ᵥ ∀̇∈ t φ = ∀ᵗ λ x → (x ∈ˢ ⟦ t ⟧ᵥ γ) ⇒ᵗ (x ∷ γ ⊨ᵥ φ)
  γ ⊨ᵥ ∃̇∈ t φ = ∃ᵗ λ x → (x ∈ˢ ⟦ t ⟧ᵥ γ) ∧ᵗ (x ∷ γ ⊨ᵥ φ)

  private
    look-cons : {n : ℕ} (x : S) (γ : Vec S n) → cons x (look γ) ≡ look (x ∷ γ)
    look-cons x γ = funExt λ { zero → refl ; (suc i) → refl }

    ev-look : {n : ℕ} (t : Term K n) (γ : Vec S n) → ⟦ t ⟧ₜ (look γ) ≡ ⟦ t ⟧ᵥ γ
    ev-look (con c) γ = refl
    ev-look (var i) γ = refl

    ev-wk-look : {n : ℕ} (t : Term K n) (x : S) (γ : Vec S n) → ⟦ wkₜ t ⟧ₜ (cons x (look γ)) ≡ ⟦ t ⟧ᵥ γ
    ev-wk-look (con c) x γ = refl
    ev-wk-look (var i) x γ = refl

  agree : {n : ℕ} (φ : Formula K n) (γ : Vec S n) → ⟦ φ ⟧ (look γ) ≡ (γ ⊨ᵥ φ)
  agree (t ∈̇ u) γ = cong₂ _∈ˢ_ (ev-look t γ) (ev-look u γ)
  agree (t ≐ u) γ = cong₂ _≈ˢ_ (ev-look t γ) (ev-look u γ)
  agree (φ ∧̇ ψ) γ = cong₂ _∧ᵗ_ (agree φ γ) (agree ψ γ)
  agree (φ ∨̇ ψ) γ = cong₂ _∨ᵗ_ (agree φ γ) (agree ψ γ)
  agree (φ ⇒̇ ψ) γ = cong₂ _⇒ᵗ_ (agree φ γ) (agree ψ γ)
  agree ⊥̇ γ = refl
  agree (∃̇ φ) γ = cong ∃ᵗ (funExt λ x → cong ⟦ φ ⟧ (look-cons x γ) ∙ agree φ (x ∷ γ))
  agree (∀̇ φ) γ = cong ∀ᵗ (funExt λ x → cong ⟦ φ ⟧ (look-cons x γ) ∙ agree φ (x ∷ γ))
  agree (∀̇∈ t φ) γ = cong ∀ᵗ (funExt λ x →
    cong₂ _⇒ᵗ_ (cong (x ∈ˢ_) (ev-wk-look t x γ)) (cong ⟦ φ ⟧ (look-cons x γ) ∙ agree φ (x ∷ γ)))
  agree (∃̇∈ t φ) γ = cong ∃ᵗ (funExt λ x →
    cong₂ _∧ᵗ_ (cong (x ∈ˢ_) (ev-wk-look t x γ)) (cong ⟦ φ ⟧ (look-cons x γ) ∙ agree φ (x ∷ γ)))
