{-# OPTIONS --cubical --safe --guardedness #-}
module FOL.ZFStructure where
open import Base.Prelude
open import FOL.Syntax using ( Term; con; var )
open import FOL.Substitution using ( Subst; _⟨_⟩ₜ; wkₜ; wk; ⇑ )
open import FOL.Hyperdoctrine using ( TruthValues; Hyperdoctrine )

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
-- The propositions of the host form a truth-value object over any carrier.

hPropTruth : ∀ {ℓ} (S : Type ℓ) → TruthValues S (hProp ℓ) ℓ
hPropTruth S = record
  { isSetΩ = isSetHProp ; ⟨_⟩ = ⟨_⟩ ; ⟨_⟩isProp = ⟨_⟩isProp ; Ω-ext = ⇔toPath
  ; ⊤ = ⊤ ; ⊥ = ⊥ ; _∧_ = _∧_ ; _∨_ = _∨_ ; _⇒_ = _⇒_
  ; ⊤-in = tt* ; ⊥-out = ⊥*-rec
  ; ∧-in = _,_ ; ∧-fst = λ p → p .fst ; ∧-snd = λ p → p .snd
  ; ∨-inl = λ a → ∣ inl a ∣₁ ; ∨-inr = λ b → ∣ inr b ∣₁
  ; ∨-elim = λ {c = c} f g → rec₁ ⟨ c ⟩isProp (⊎-rec f g)
  ; ⇒-intro = λ f → f ; ⇒-elim = λ f → f
  ; ∃[_] = λ f → ∃[ x ∶ S ] f x ; ∀[_] = λ f → ∀[ x ∶ S ] f x
  ; ∃-intro = λ x fx → ∣ x , fx ∣₁
  ; ∃-elim = λ {c = c} f → rec₁ ⟨ c ⟩isProp (λ p → f (p .fst) (p .snd))
  ; ∀-intro = λ f → f ; ∀-elim = λ f → f
  }

-- The membership and class vocabulary for any truth-value object.
module TruthView {ℓ ℓΩ ℓT} {Ω : Type ℓΩ} (𝒮 : ZFStructure ℓ Ω)
                 (𝒯 : TruthValues (ZFStructure.S 𝒮) Ω ℓT) where
  open ZFStructure 𝒮 public
  private module T = TruthValues 𝒯

  infix 20 _∈ᵗ_
  _∈ᵗ_ : S → S → Type ℓT
  x ∈ᵗ y = T.⟨ x ∈ˢ y ⟩

  Transitive : (S → hProp ℓ) → Type (ℓ-max ℓ ℓT)
  Transitive M = ∀ {x y} → y ∈ᵗ x → x ∈ᶜ M → y ∈ᶜ M

------------------------------------------------------------------------
-- A structure with a truth-value object determines a first-order
-- hyperdoctrine: predicates on S^n are maps from environments to Ω, and
-- each operation is computed pointwise, as in Tarski's truth definition.

module Semantic {ℓ ℓΩ ℓT ℓK} {Ω : Type ℓΩ} (𝒮 : ZFStructure ℓ Ω)
                (𝒯 : TruthValues (ZFStructure.S 𝒮) Ω ℓT)
                {K : Type ℓK} (ι : K → ZFStructure.S 𝒮) where
  open ZFStructure 𝒮
  private module T = TruthValues 𝒯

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

  hyperdoctrine : Hyperdoctrine K (ℓ-max ℓ ℓΩ) (ℓ-max ℓ ℓT)
  hyperdoctrine = record
    { Pred      = Predicate
    ; isSetPred = isSetΠ λ _ → T.isSetΩ
    ; _≤_       = λ p q → (ρ : Env _) → T.⟨ p ρ ⟩ → T.⟨ q ρ ⟩
    ; isProp≤   = isPropΠ2 λ ρ _ → T.⟨ _ ⟩isProp
    ; ≤-refl    = λ ρ x → x
    ; ≤-trans   = λ f g ρ x → g ρ (f ρ x)
    ; ≤-antisym = λ f g → funExt λ ρ → T.Ω-ext (f ρ) (g ρ)
    ; ⊤         = λ _ → T.⊤
    ; ⊥         = λ _ → T.⊥
    ; _∧_       = λ p q ρ → p ρ T.∧ q ρ
    ; _∨_       = λ p q ρ → p ρ T.∨ q ρ
    ; _⇒_       = λ p q ρ → p ρ T.⇒ q ρ
    ; ⊤-max     = λ ρ _ → T.⊤-in
    ; ⊥-min     = λ ρ x → ⊥₀-rec (T.⊥-out x)
    ; ∧-intro   = λ f g ρ x → T.∧-in (f ρ x) (g ρ x)
    ; ∧-fst     = λ ρ → T.∧-fst
    ; ∧-snd     = λ ρ → T.∧-snd
    ; ∨-inl     = λ ρ → T.∨-inl
    ; ∨-inr     = λ ρ → T.∨-inr
    ; ∨-elim    = λ f g ρ → T.∨-elim (f ρ) (g ρ)
    ; ⇒-intro   = λ f ρ c → T.⇒-intro λ a → f ρ (T.∧-in c a)
    ; ⇒-elim    = λ ρ x → T.⇒-elim (T.∧-fst x) (T.∧-snd x)
    ; _[_]      = λ p σ ρ → p (env σ ρ)
    ; []-mono   = λ σ f ρ → f (env σ ρ)
    ; []-id     = λ a → refl
    ; []-comp   = λ a σ τ → funExt λ ρ → cong a (funExt λ i → sym (ev-sub (σ i) τ ρ))
    ; []-⊤      = λ σ → refl
    ; []-⊥      = λ σ → refl
    ; []-∧      = λ a b σ → refl
    ; []-∨      = λ a b σ → refl
    ; []-⇒      = λ a b σ → refl
    ; ∃[_]      = λ p ρ → T.∃[ (λ x → p (cons x ρ)) ]
    ; ∀[_]      = λ p ρ → T.∀[ (λ x → p (cons x ρ)) ]
    ; ∃-unit    = λ a ρ x → T.∃-intro (ρ zero) (subst (λ r → T.⟨ a r ⟩) (sym (env-wk ρ)) x)
    ; ∃-elim    = λ f ρ → T.∃-elim λ x h → f (cons x ρ) h
    ; ∀-counit  = λ a ρ h → subst (λ r → T.⟨ a r ⟩) (env-wk ρ) (T.∀-elim h (ρ zero))
    ; ∀-intro   = λ f ρ h → T.∀-intro λ x → f (cons x ρ) h
    ; BC-∃      = λ a σ → funExt λ ρ → cong T.∃[_] (funExt λ x → cong a (sym (env-⇑ σ x ρ)))
    ; BC-∀      = λ a σ → funExt λ ρ → cong T.∀[_] (funExt λ x → cong a (sym (env-⇑ σ x ρ)))
    ; ∈         = λ ρ → ρ zero ∈ˢ ρ (suc zero)
    ; ≈         = λ ρ → ρ zero ≈ˢ ρ (suc zero)
    }

  boolean : T.isClassical → Hyperdoctrine.isBoolean hyperdoctrine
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
