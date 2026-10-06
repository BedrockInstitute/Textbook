{-# OPTIONS --cubical --safe --guardedness #-}
module FOL.ZFStructure where
open import Base.Prelude
open import FOL.Syntax using ( Term; con; var )
open import FOL.Substitution using ( Subst; _⟨_⟩ₜ; wkₜ; wk; ⇑ )
open import FOL.Hyperdoctrine using ( Hyperdoctrine )

open import Cubical.Foundations.HLevels using ( isSetΠ; isPropΠ2 )
record ZFStructure (ℓ : Level) {ℓΩ : Level} (Ω : Type ℓΩ)
  : Type (ℓ-max (ℓ-suc ℓ) ℓΩ) where
  field
    S         : Type ℓ
    isSetS    : isSet S
    _≈ˢ_ _∈ˢ_ : S → S → Ω

  infix 20 _≈ˢ_ _∈ˢ_
ZFStructureₕ : (ℓ : Level) → Type (ℓ-suc ℓ)
ZFStructureₕ ℓ = ZFStructure ℓ (hProp ℓ)
module hPropView {ℓ} (𝒮 : ZFStructureₕ ℓ) where
  open ZFStructure 𝒮 public
  infix 20 _∈ᵗ_
  _∈ᵗ_ : S → S → Type ℓ
  x ∈ᵗ y = ⟨ x ∈ˢ y ⟩
  Transitive : (S → hProp ℓ) → Type ℓ
  Transitive M = ∀ {x y} → y ∈ᵗ x → x ∈ᶜ M → y ∈ᶜ M
------------------------------------------------------------------------
-- Truth-value objects over a carrier.  Quantifiers range over the carrier
-- only, and disjunction and existence are eliminated only into truth
-- values: exactly what hProp and the null propositions both provide.

record TruthValues {ℓ ℓΩ} (S : Type ℓ) (Ω : Type ℓΩ) (ℓT : Level)
  : Type (ℓ-max (ℓ-max ℓ ℓΩ) (ℓ-suc ℓT)) where
  infixr 7 _∧ˢ_
  infixr 6 _∨ˢ_
  infixr 5 _⇒ˢ_
  field
    isSetΩ    : isSet Ω
    ⟨_⟩ᵗ      : Ω → Type ℓT
    isProp⟨⟩ᵗ : (a : Ω) → isProp ⟨ a ⟩ᵗ
    Ω-ext     : {a b : Ω} → (⟨ a ⟩ᵗ → ⟨ b ⟩ᵗ) → (⟨ b ⟩ᵗ → ⟨ a ⟩ᵗ) → a ≡ b
    ⊤ˢ ⊥ˢ     : Ω
    _∧ˢ_ _∨ˢ_ _⇒ˢ_ : Ω → Ω → Ω
    ⊤ˢ-in     : ⟨ ⊤ˢ ⟩ᵗ
    ⊥ˢ-out    : ⟨ ⊥ˢ ⟩ᵗ → ⊥₀
    ∧ˢ-in     : {a b : Ω} → ⟨ a ⟩ᵗ → ⟨ b ⟩ᵗ → ⟨ a ∧ˢ b ⟩ᵗ
    ∧ˢ-fst    : {a b : Ω} → ⟨ a ∧ˢ b ⟩ᵗ → ⟨ a ⟩ᵗ
    ∧ˢ-snd    : {a b : Ω} → ⟨ a ∧ˢ b ⟩ᵗ → ⟨ b ⟩ᵗ
    ∨ˢ-inl    : {a b : Ω} → ⟨ a ⟩ᵗ → ⟨ a ∨ˢ b ⟩ᵗ
    ∨ˢ-inr    : {a b : Ω} → ⟨ b ⟩ᵗ → ⟨ a ∨ˢ b ⟩ᵗ
    ∨ˢ-elim   : {a b c : Ω} → (⟨ a ⟩ᵗ → ⟨ c ⟩ᵗ) → (⟨ b ⟩ᵗ → ⟨ c ⟩ᵗ) → ⟨ a ∨ˢ b ⟩ᵗ → ⟨ c ⟩ᵗ
    ⇒ˢ-intro  : {a b : Ω} → (⟨ a ⟩ᵗ → ⟨ b ⟩ᵗ) → ⟨ a ⇒ˢ b ⟩ᵗ
    ⇒ˢ-elim   : {a b : Ω} → ⟨ a ⇒ˢ b ⟩ᵗ → ⟨ a ⟩ᵗ → ⟨ b ⟩ᵗ
    ∃ˢ ∀ˢ     : (S → Ω) → Ω
    ∃ˢ-intro  : {f : S → Ω} (x : S) → ⟨ f x ⟩ᵗ → ⟨ ∃ˢ f ⟩ᵗ
    ∃ˢ-elim   : {f : S → Ω} {c : Ω} → ((x : S) → ⟨ f x ⟩ᵗ → ⟨ c ⟩ᵗ) → ⟨ ∃ˢ f ⟩ᵗ → ⟨ c ⟩ᵗ
    ∀ˢ-intro  : {f : S → Ω} → ((x : S) → ⟨ f x ⟩ᵗ) → ⟨ ∀ˢ f ⟩ᵗ
    ∀ˢ-elim   : {f : S → Ω} → ⟨ ∀ˢ f ⟩ᵗ → (x : S) → ⟨ f x ⟩ᵗ

  isClassical : Type (ℓ-max ℓΩ ℓT)
  isClassical = (a : Ω) → ⟨ a ∨ˢ (a ⇒ˢ ⊥ˢ) ⟩ᵗ

-- The propositions of the host form a truth-value object over any carrier.
hPropTruth : ∀ {ℓ} (S : Type ℓ) → TruthValues S (hProp ℓ) ℓ
hPropTruth S = record
  { isSetΩ = isSetHProp ; ⟨_⟩ᵗ = ⟨_⟩ ; isProp⟨⟩ᵗ = λ a → ⟨ a ⟩isProp ; Ω-ext = ⇔toPath
  ; ⊤ˢ = ⊥ ⇒ ⊥ ; ⊥ˢ = ⊥ ; _∧ˢ_ = _⊓_ ; _∨ˢ_ = _⊔_ ; _⇒ˢ_ = _⇒_
  ; ⊤ˢ-in = λ x → x ; ⊥ˢ-out = ⊥*-rec
  ; ∧ˢ-in = _,_ ; ∧ˢ-fst = λ p → p .fst ; ∧ˢ-snd = λ p → p .snd
  ; ∨ˢ-inl = λ a → ∣ inl a ∣₁ ; ∨ˢ-inr = λ b → ∣ inr b ∣₁
  ; ∨ˢ-elim = λ {c = c} f g → rec₁ ⟨ c ⟩isProp (⊎-rec f g)
  ; ⇒ˢ-intro = λ f → f ; ⇒ˢ-elim = λ f → f
  ; ∃ˢ = λ f → ∃[ x ∶ S ] f x ; ∀ˢ = λ f → ∀[ x ∶ S ] f x
  ; ∃ˢ-intro = λ x fx → ∣ x , fx ∣₁
  ; ∃ˢ-elim = λ {c = c} f → rec₁ ⟨ c ⟩isProp (λ p → f (p .fst) (p .snd))
  ; ∀ˢ-intro = λ f → f ; ∀ˢ-elim = λ f → f
  }

-- The membership and class vocabulary for any truth-value object.
module TruthView {ℓ ℓΩ ℓT} {Ω : Type ℓΩ} (𝒮 : ZFStructure ℓ Ω)
                 (𝒯 : TruthValues (ZFStructure.S 𝒮) Ω ℓT) where
  open ZFStructure 𝒮 public
  open TruthValues 𝒯 using ( ⟨_⟩ᵗ )

  infix 20 _∈ᵗ_
  _∈ᵗ_ : S → S → Type ℓT
  x ∈ᵗ y = ⟨ x ∈ˢ y ⟩ᵗ

  Transitive : (S → hProp ℓ) → Type (ℓ-max ℓ ℓT)
  Transitive M = ∀ {x y} → y ∈ᵗ x → x ∈ᶜ M → y ∈ᶜ M

------------------------------------------------------------------------
-- A structure with a truth-value object determines a first-order
-- hyperdoctrine: predicates on S^n are maps from environments to Ω.

module Semantic {ℓ ℓΩ ℓT ℓK} {Ω : Type ℓΩ} (𝒮 : ZFStructure ℓ Ω)
                (𝒯 : TruthValues (ZFStructure.S 𝒮) Ω ℓT)
                {K : Type ℓK} (ι : K → ZFStructure.S 𝒮) where
  open ZFStructure 𝒮
  open TruthValues 𝒯

  Env : ℕ → Type ℓ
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
    ev-sub : {n m : ℕ} (t : Term K n) (σ : Subst n m) (ρ : Env m)
           → ⟦ t ⟨ σ ⟩ₜ ⟧ₜ ρ ≡ ⟦ t ⟧ₜ (env σ ρ)
    ev-sub (con c) σ ρ = refl
    ev-sub (var i) σ ρ = refl

    ev-wk : {n : ℕ} (t : Term K n) (x : S) (ρ : Env n) → ⟦ wkₜ t ⟧ₜ (cons x ρ) ≡ ⟦ t ⟧ₜ ρ
    ev-wk (con c) x ρ = refl
    ev-wk (var i) x ρ = refl

    env-⇑ : {n m : ℕ} (σ : Subst n m) (x : S) (ρ : Env m) → env (⇑ σ) (cons x ρ) ≡ cons x (env σ ρ)
    env-⇑ σ x ρ = funExt λ { zero → refl ; (suc i) → ev-wk (σ i) x ρ }

    env-wk : {n : ℕ} (ρ : Env (suc n)) → cons (ρ zero) (env wk ρ) ≡ ρ
    env-wk ρ = funExt λ { zero → refl ; (suc i) → refl }

  Predicate : ℕ → Type (ℓ-max ℓ ℓΩ)
  Predicate n = Env n → Ω

  infix 3 _≤ᵖ_
  _≤ᵖ_ : {n : ℕ} → Predicate n → Predicate n → Type (ℓ-max ℓ ℓT)
  p ≤ᵖ q = (ρ : _) → ⟨ p ρ ⟩ᵗ → ⟨ q ρ ⟩ᵗ

  ∃ᵖ ∀ᵖ : {n : ℕ} → Predicate (suc n) → Predicate n
  ∃ᵖ p ρ = ∃ˢ λ x → p (cons x ρ)
  ∀ᵖ p ρ = ∀ˢ λ x → p (cons x ρ)

  infixl 8 _[_]ᵖ
  _[_]ᵖ : {n m : ℕ} → Predicate n → Subst n m → Predicate m
  (p [ σ ]ᵖ) ρ = p (env σ ρ)

  hyperdoctrine : Hyperdoctrine K (ℓ-max ℓ ℓΩ) (ℓ-max ℓ ℓT)
  hyperdoctrine = record
    { Pred      = Predicate
    ; isSetPred = isSetΠ λ _ → isSetΩ
    ; _≤_       = _≤ᵖ_
    ; isProp≤   = isPropΠ2 λ ρ _ → isProp⟨⟩ᵗ _
    ; ≤-refl    = λ ρ x → x
    ; ≤-trans   = λ f g ρ x → g ρ (f ρ x)
    ; ≤-antisym = λ f g → funExt λ ρ → Ω-ext (f ρ) (g ρ)
    ; ⊤ᴴ        = λ _ → ⊤ˢ
    ; ⊥ᴴ        = λ _ → ⊥ˢ
    ; _∧ᴴ_      = λ p q ρ → p ρ ∧ˢ q ρ
    ; _∨ᴴ_      = λ p q ρ → p ρ ∨ˢ q ρ
    ; _⇒ᴴ_      = λ p q ρ → p ρ ⇒ˢ q ρ
    ; ⊤ᴴ-max    = λ ρ _ → ⊤ˢ-in
    ; ⊥ᴴ-min    = λ ρ x → ⊥₀-rec (⊥ˢ-out x)
    ; ∧ᴴ-intro  = λ f g ρ x → ∧ˢ-in (f ρ x) (g ρ x)
    ; ∧ᴴ-fst    = λ ρ → ∧ˢ-fst
    ; ∧ᴴ-snd    = λ ρ → ∧ˢ-snd
    ; ∨ᴴ-inl    = λ ρ → ∨ˢ-inl
    ; ∨ᴴ-inr    = λ ρ → ∨ˢ-inr
    ; ∨ᴴ-elim   = λ f g ρ → ∨ˢ-elim (f ρ) (g ρ)
    ; ⇒ᴴ-intro  = λ f ρ c → ⇒ˢ-intro λ a → f ρ (∧ˢ-in c a)
    ; ⇒ᴴ-elim   = λ ρ x → ⇒ˢ-elim (∧ˢ-fst x) (∧ˢ-snd x)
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
    ; ∃-unit    = λ a ρ x → ∃ˢ-intro (ρ zero) (subst (λ r → ⟨ a r ⟩ᵗ) (sym (env-wk ρ)) x)
    ; ∃-elim    = λ f ρ → ∃ˢ-elim λ x h → f (cons x ρ) h
    ; ∀-counit  = λ a ρ h → subst (λ r → ⟨ a r ⟩ᵗ) (env-wk ρ) (∀ˢ-elim h (ρ zero))
    ; ∀-intro   = λ f ρ h → ∀ˢ-intro λ x → f (cons x ρ) h
    ; BC-∃      = λ a σ → funExt λ ρ → cong ∃ˢ (funExt λ x → cong a (sym (env-⇑ σ x ρ)))
    ; BC-∀      = λ a σ → funExt λ ρ → cong ∀ˢ (funExt λ x → cong a (sym (env-⇑ σ x ρ)))
    ; ∈ᴴ        = λ ρ → ρ zero ∈ˢ ρ (suc zero)
    ; ≈ᴴ        = λ ρ → ρ zero ≈ˢ ρ (suc zero)
    }

  boolean : isClassical → Hyperdoctrine.isBoolean hyperdoctrine
  boolean em a ρ _ = em (a ρ)


open ZFStructure using ( S; isSetS )
infixl 21 _↾_
_↾_ : ∀ {ℓ ℓΩ} {Ω : Type ℓΩ} (𝒮 : ZFStructure ℓ Ω)
    → (S 𝒮 → hProp ℓ) → ZFStructure ℓ Ω
_↾_ {ℓ} 𝒮 M = record
  { S      = Σ[ x ∶ S 𝒮 ] (x ∈ᶜ M)
  ; isSetS = isSetClass (isSetS 𝒮) (λ x → ⟨ M x ⟩isProp)
  ; _≈ˢ_   = λ a b → a .fst ≈ˢ b .fst
  ; _∈ˢ_   = λ a b → a .fst ∈ˢ b .fst }
  where open ZFStructure 𝒮 using ( _≈ˢ_; _∈ˢ_ )
↾-reflects : ∀ {ℓ ℓΩ} {Ω : Type ℓΩ} {𝒮 : ZFStructure ℓ Ω}
             {M : S 𝒮 → hProp ℓ} {a b : S (𝒮 ↾ M)}
           → a .fst ≡ b .fst → a ≡ b
↾-reflects {M = M} = Σ≡Prop (λ x → ⟨ M x ⟩isProp)
