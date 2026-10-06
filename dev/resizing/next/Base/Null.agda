{-# OPTIONS --cubical --safe --guardedness #-}
module Base.Null where

open import Base.Prelude

open import Cubical.Foundations.HLevels using ( isPropΠ3; isSetΣ )

------------------------------------------------------------------------
-- Dense propositions.

isDense : ∀ {ℓ} → hProp ℓ → Type ℓ
isDense P = ⟨ ¬ ¬ P ⟩

------------------------------------------------------------------------
-- Null propositions: closed under gluing along small dense propositions.

isNull : ∀ {ℓ} (ℓ₀ : Level) → hProp ℓ → Type (ℓ-max ℓ (ℓ-suc ℓ₀))
isNull ℓ₀ Q = (P : hProp ℓ₀) → isDense P → (⟨ P ⟩ → ⟨ Q ⟩) → ⟨ Q ⟩

isPropIsNull : ∀ {ℓ} (ℓ₀ : Level) (Q : hProp ℓ) → isProp (isNull ℓ₀ Q)
isPropIsNull ℓ₀ Q = isPropΠ3 λ _ _ _ → ⟨ Q ⟩isProp

hProp♯ : (ℓ₀ ℓ : Level) → Type (ℓ-max (ℓ-suc ℓ) (ℓ-suc ℓ₀))
hProp♯ ℓ₀ ℓ = Σ[ Q ∶ hProp (ℓ-max ℓ₀ ℓ) ] isNull ℓ₀ Q

isSetHProp♯ : (ℓ₀ ℓ : Level) → isSet (hProp♯ ℓ₀ ℓ)
isSetHProp♯ ℓ₀ ℓ = isSetΣ isSetHProp λ Q → isProp→isSet (isPropIsNull ℓ₀ Q)

hProp♯≡ : ∀ {ℓ₀ ℓ} {A B : hProp♯ ℓ₀ ℓ}
        → (⟨ A .fst ⟩ → ⟨ B .fst ⟩) → (⟨ B .fst ⟩ → ⟨ A .fst ⟩) → A ≡ B
hProp♯≡ {ℓ₀} f g = Σ≡Prop (isPropIsNull ℓ₀) (⇔toPath f g)

------------------------------------------------------------------------
-- Stable propositions are null; null propositions are closed under the
-- connectives that do not create information.

stable→null : ∀ {ℓ} (ℓ₀ : Level) (Q : hProp ℓ) → (⟨ ¬ ¬ Q ⟩ → ⟨ Q ⟩) → isNull ℓ₀ Q
stable→null ℓ₀ Q st P d f = st λ nq → d λ p → nq (f p)

nullΠ : ∀ {ℓ ℓ'} (ℓ₀ : Level) {A : Type ℓ'} (Q : A → hProp ℓ)
      → ((a : A) → isNull ℓ₀ (Q a))
      → isNull ℓ₀ (((a : A) → ⟨ Q a ⟩) , isPropΠ λ a → ⟨ Q a ⟩isProp)
nullΠ ℓ₀ Q n P d f a = n a P d λ p → f p a

null⊓ : ∀ {ℓ ℓ'} (ℓ₀ : Level) (Q : hProp ℓ) (R : hProp ℓ')
      → isNull ℓ₀ Q → isNull ℓ₀ R → isNull ℓ₀ (Q ⊓ R)
null⊓ ℓ₀ Q R nQ nR P d f = nQ P d (λ p → f p .fst) , nR P d (λ p → f p .snd)

null⇒ : ∀ {ℓ ℓ'} (ℓ₀ : Level) (Q : hProp ℓ) (R : hProp ℓ')
      → isNull ℓ₀ R → isNull ℓ₀ (Q ⇒ R)
null⇒ ℓ₀ Q R nR P d f q = nR P d λ p → f p q

null⊥ : ∀ {ℓ} (ℓ₀ : Level) → isNull ℓ₀ (⊥ {ℓ})
null⊥ ℓ₀ P d f = ⊥₀-rec (d λ p → ⊥*-rec (f p))

null¬ : ∀ {ℓ} (ℓ₀ : Level) (Q : hProp ℓ) → isNull ℓ₀ (¬ Q)
null¬ ℓ₀ Q P d f q = d λ p → f p q

------------------------------------------------------------------------
-- The null propositions form a sheaf of truth values.

glue♯ : ∀ {ℓ₀ ℓ} (P : hProp ℓ₀) → isDense P → (⟨ P ⟩ → hProp♯ ℓ₀ ℓ) → hProp♯ ℓ₀ ℓ
glue♯ {ℓ₀} P d h =
  (((p : ⟨ P ⟩) → ⟨ h p .fst ⟩) , isPropΠ λ p → ⟨ h p .fst ⟩isProp) ,
  nullΠ ℓ₀ (λ p → h p .fst) (λ p → h p .snd)

glue♯-β : ∀ {ℓ₀ ℓ} (P : hProp ℓ₀) (d : isDense P) (h : ⟨ P ⟩ → hProp♯ ℓ₀ ℓ) (p : ⟨ P ⟩)
        → glue♯ {ℓ₀} {ℓ} P d h ≡ h p
glue♯-β {ℓ₀} {ℓ} P d h p =
  hProp♯≡ {ℓ₀} {ℓ} (λ k → k p) (λ x q → subst (λ r → ⟨ h r .fst ⟩) (⟨ P ⟩isProp p q) x)

sep♯ : ∀ {ℓ₀ ℓ} (P : hProp ℓ₀) → isDense P → (A B : hProp♯ ℓ₀ ℓ)
     → (⟨ P ⟩ → A ≡ B) → A ≡ B
sep♯ {ℓ₀} {ℓ} P d A B k =
  hProp♯≡ {ℓ₀} {ℓ} (λ a → B .snd P d λ p → transport (cong (λ X → ⟨ X .fst ⟩) (k p)) a)
          (λ b → A .snd P d λ p → transport (cong (λ X → ⟨ X .fst ⟩) (sym (k p))) b)

------------------------------------------------------------------------
-- The sheaf existential: propositional truncation, sheafified along small
-- dense propositions.  Strictly positive in X, unlike ¬ ¬ X.

data ∥_∥♯[_] {ℓ} (X : Type ℓ) (ℓ₀ : Level) : Type (ℓ-max ℓ (ℓ-suc ℓ₀)) where
  ∣_∣♯   : X → ∥ X ∥♯[ ℓ₀ ]
  squash♯ : isProp ∥ X ∥♯[ ℓ₀ ]
  dense♯  : (P : hProp ℓ₀) → isDense P → (⟨ P ⟩ → ∥ X ∥♯[ ℓ₀ ]) → ∥ X ∥♯[ ℓ₀ ]

∥_∥♯ₚ[_] : ∀ {ℓ} (X : Type ℓ) (ℓ₀ : Level) → hProp (ℓ-max ℓ (ℓ-suc ℓ₀))
∥ X ∥♯ₚ[ ℓ₀ ] = ∥ X ∥♯[ ℓ₀ ] , squash♯

isNull∥∥♯ : ∀ {ℓ} {ℓ₀ : Level} (X : Type ℓ) → isNull ℓ₀ ∥ X ∥♯ₚ[ ℓ₀ ]
isNull∥∥♯ X = dense♯

rec♯ : ∀ {ℓ ℓ'} {ℓ₀ : Level} {X : Type ℓ} (Q : hProp ℓ') → isNull ℓ₀ Q
     → (X → ⟨ Q ⟩) → ∥ X ∥♯[ ℓ₀ ] → ⟨ Q ⟩
rec♯ Q n f ∣ x ∣♯ = f x
rec♯ Q n f (squash♯ a b i) = ⟨ Q ⟩isProp (rec♯ Q n f a) (rec♯ Q n f b) i
rec♯ Q n f (dense♯ P d h) = n P d λ p → rec♯ Q n f (h p)

bind♯ : ∀ {ℓ ℓ'} {ℓ₀ : Level} {X : Type ℓ} {Y : Type ℓ'}
      → ∥ X ∥♯[ ℓ₀ ] → (X → ∥ Y ∥♯[ ℓ₀ ]) → ∥ Y ∥♯[ ℓ₀ ]
bind♯ {Y = Y} t f = rec♯ ∥ Y ∥♯ₚ[ _ ] (isNull∥∥♯ Y) f t

map♯ : ∀ {ℓ ℓ'} {ℓ₀ : Level} {X : Type ℓ} {Y : Type ℓ'}
     → (X → Y) → ∥ X ∥♯[ ℓ₀ ] → ∥ Y ∥♯[ ℓ₀ ]
map♯ f t = bind♯ t λ x → ∣ f x ∣♯

-- One direction needs no axiom: the sheaf existential gives ¬ ¬ ∥ X ∥₁.
∥∥♯→¬¬ : ∀ {ℓ} {ℓ₀ : Level} {X : Type ℓ} → ∥ X ∥♯[ ℓ₀ ] → ⟨ ¬ ¬ (∥ X ∥₁ , squash₁) ⟩
∥∥♯→¬¬ {X = X} = rec♯ (¬ ¬ (∥ X ∥₁ , squash₁)) (null¬ _ (¬ (∥ X ∥₁ , squash₁)))
  λ x nx → nx ∣ x ∣₁

------------------------------------------------------------------------
-- The truth values of the sheaf logic at the levels used for set theory:
-- dense propositions are small (level ℓ), truth values live at level ℓ+1.

Ω♯ : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
Ω♯ ℓ = hProp♯ ℓ (ℓ-suc ℓ)

module Connectives {ℓ : Level} where

  infixr 6 _∧♯_
  infixr 5 _∨♯_
  infixr 4 _⇒♯_

  _∧♯_ : Ω♯ ℓ → Ω♯ ℓ → Ω♯ ℓ
  A ∧♯ B = (A .fst ⊓ B .fst) , null⊓ ℓ (A .fst) (B .fst) (A .snd) (B .snd)

  _∨♯_ : Ω♯ ℓ → Ω♯ ℓ → Ω♯ ℓ
  A ∨♯ B = ∥ ⟨ A .fst ⟩ ⊎ ⟨ B .fst ⟩ ∥♯ₚ[ ℓ ] , isNull∥∥♯ _

  _⇒♯_ : Ω♯ ℓ → Ω♯ ℓ → Ω♯ ℓ
  A ⇒♯ B = (A .fst ⇒ B .fst) , null⇒ ℓ (A .fst) (B .fst) (B .snd)

  ⊥♯ : Ω♯ ℓ
  ⊥♯ = ⊥ , null⊥ ℓ

  infix 7 ¬♯_
  ¬♯_ : Ω♯ ℓ → Ω♯ ℓ
  ¬♯ A = A ⇒♯ ⊥♯

  ∃♯ : {X : Type (ℓ-suc ℓ)} → (X → Ω♯ ℓ) → Ω♯ ℓ
  ∃♯ {X} F = ∥ Σ[ x ∶ X ] ⟨ F x .fst ⟩ ∥♯ₚ[ ℓ ] , isNull∥∥♯ _

  ∀♯ : {X : Type (ℓ-suc ℓ)} → (X → Ω♯ ℓ) → Ω♯ ℓ
  ∀♯ {X} F = (((x : X) → ⟨ F x .fst ⟩) , isPropΠ λ x → ⟨ F x .fst ⟩isProp) ,
             nullΠ ℓ (λ x → F x .fst) (λ x → F x .snd)
