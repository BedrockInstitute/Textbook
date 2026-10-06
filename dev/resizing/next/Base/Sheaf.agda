{-# OPTIONS --cubical --safe --guardedness #-}
module Base.Sheaf where

open import Base.Prelude

open import Cubical.Foundations.Prelude using ( isProp→PathP )
open import Cubical.Foundations.Path using ( isProp→SquareP )
open import Cubical.Foundations.HLevels using ( isPropΠ2; isSetΣ )
open import Cubical.Foundations.Equiv
  using ( isEquiv; isPropIsEquiv; invIsEq; secIsEq; retIsEq )

------------------------------------------------------------------------
-- Dense propositions: those that cannot be refuted.

isDense : ∀ {ℓ} → hProp ℓ → Type ℓ
isDense P = ⟨ ¬ ¬ P ⟩

------------------------------------------------------------------------
-- Sheaves: every family indexed by a small dense proposition has exactly
-- one glued value.

isSheaf : ∀ {ℓ} (ℓ₀ : Level) → Type ℓ → Type (ℓ-max ℓ (ℓ-suc ℓ₀))
isSheaf ℓ₀ Y = (P : hProp ℓ₀) → isDense P → isEquiv (λ (y : Y) (_ : ⟨ P ⟩) → y)

isPropIsSheaf : ∀ {ℓ} (ℓ₀ : Level) (Y : Type ℓ) → isProp (isSheaf ℓ₀ Y)
isPropIsSheaf ℓ₀ Y = isPropΠ2 λ _ _ → isPropIsEquiv _

module _ {ℓ ℓ₀ : Level} {Y : Type ℓ} (s : isSheaf ℓ₀ Y) where

  glueSheaf : (P : hProp ℓ₀) → isDense P → (⟨ P ⟩ → Y) → Y
  glueSheaf P d = invIsEq (s P d)

  glueSheaf-β : (P : hProp ℓ₀) (d : isDense P) (h : ⟨ P ⟩ → Y) (p : ⟨ P ⟩)
              → glueSheaf P d h ≡ h p
  glueSheaf-β P d h p i = secIsEq (s P d) h i p

  sepSheaf : (P : hProp ℓ₀) → isDense P → (a b : Y) → (⟨ P ⟩ → a ≡ b) → a ≡ b
  sepSheaf P d a b k =
    sym (retIsEq (s P d) a) ∙ cong (invIsEq (s P d)) (funExt k) ∙ retIsEq (s P d) b

isSheafΠ : ∀ {ℓ ℓ'} {ℓ₀ : Level} {A : Type ℓ'} {B : A → Type ℓ}
         → ((a : A) → isSheaf ℓ₀ (B a)) → isSheaf ℓ₀ ((a : A) → B a)
isSheafΠ {B = B} s P d = isoToEquiv (iso (λ f _ → f) inv sec ret) .snd
  where
  inv : (⟨ P ⟩ → (a : _) → B a) → (a : _) → B a
  inv h a = glueSheaf (s a) P d (λ p → h p a)
  sec : (h : ⟨ P ⟩ → (a : _) → B a) → (λ _ → inv h) ≡ h
  sec h = funExt λ p → funExt λ a → glueSheaf-β (s a) P d (λ p → h p a) p
  ret : (f : (a : _) → B a) → inv (λ _ → f) ≡ f
  ret f = funExt λ a → retIsEq (s a P d) (f a)

------------------------------------------------------------------------
-- Propositions that are sheaves: whatever follows from a dense hypothesis
-- holds.

sheafProp : ∀ {ℓ} {ℓ₀ : Level} (Q : hProp ℓ)
          → ((P : hProp ℓ₀) → isDense P → (⟨ P ⟩ → ⟨ Q ⟩) → ⟨ Q ⟩)
          → isSheaf ℓ₀ ⟨ Q ⟩
sheafProp Q g P d = isoToEquiv (iso (λ q _ → q) (g P d)
  (λ h → funExt λ _ → ⟨ Q ⟩isProp _ _) (λ _ → ⟨ Q ⟩isProp _ _)) .snd

hProp♯ : (ℓ₀ ℓ : Level) → Type (ℓ-max (ℓ-suc ℓ) (ℓ-suc ℓ₀))
hProp♯ ℓ₀ ℓ = Σ[ Q ∶ hProp (ℓ-max ℓ₀ ℓ) ] isSheaf ℓ₀ ⟨ Q ⟩

isSetHProp♯ : (ℓ₀ ℓ : Level) → isSet (hProp♯ ℓ₀ ℓ)
isSetHProp♯ ℓ₀ ℓ = isSetΣ isSetHProp λ Q → isProp→isSet (isPropIsSheaf ℓ₀ ⟨ Q ⟩)

hProp♯≡ : ∀ {ℓ₀ ℓ} {A B : hProp♯ ℓ₀ ℓ}
        → (⟨ A .fst ⟩ → ⟨ B .fst ⟩) → (⟨ B .fst ⟩ → ⟨ A .fst ⟩) → A ≡ B
hProp♯≡ {ℓ₀} f g = Σ≡Prop (λ Q → isPropIsSheaf ℓ₀ ⟨ Q ⟩) (⇔toPath f g)

stable→sheaf : ∀ {ℓ} (ℓ₀ : Level) (Q : hProp ℓ) → (⟨ ¬ ¬ Q ⟩ → ⟨ Q ⟩) → isSheaf ℓ₀ ⟨ Q ⟩
stable→sheaf ℓ₀ Q st = sheafProp Q λ P d f → st λ nq → d λ p → nq (f p)

sheaf⊓ : ∀ {ℓ ℓ'} {ℓ₀ : Level} (Q : hProp ℓ) (R : hProp ℓ')
       → isSheaf ℓ₀ ⟨ Q ⟩ → isSheaf ℓ₀ ⟨ R ⟩ → isSheaf ℓ₀ ⟨ Q ⊓ R ⟩
sheaf⊓ Q R sQ sR = sheafProp (Q ⊓ R) λ P d f →
  glueSheaf sQ P d (λ p → f p .fst) , glueSheaf sR P d (λ p → f p .snd)

sheaf⊥ : ∀ {ℓ} {ℓ₀ : Level} → isSheaf ℓ₀ ⟨ ⊥ {ℓ} ⟩
sheaf⊥ = sheafProp ⊥ λ P d f → ⊥₀-rec (d λ p → ⊥*-rec (f p))

sheaf¬ : ∀ {ℓ} {ℓ₀ : Level} (Q : hProp ℓ) → isSheaf ℓ₀ ⟨ ¬ Q ⟩
sheaf¬ Q = sheafProp (¬ Q) λ P d f q → d λ p → f p q

-- The sheaf propositions themselves form a sheaf of truth values.
module _ {ℓ₀ ℓ : Level} where

  glueHProp♯ : (P : hProp ℓ₀) → isDense P → (⟨ P ⟩ → hProp♯ ℓ₀ ℓ) → hProp♯ ℓ₀ ℓ
  glueHProp♯ P d h =
    (((p : ⟨ P ⟩) → ⟨ h p .fst ⟩) , isPropΠ λ p → ⟨ h p .fst ⟩isProp) ,
    isSheafΠ λ p → h p .snd

  glueHProp♯-β : (P : hProp ℓ₀) (d : isDense P) (h : ⟨ P ⟩ → hProp♯ ℓ₀ ℓ) (p : ⟨ P ⟩)
               → glueHProp♯ P d h ≡ h p
  glueHProp♯-β P d h p =
    hProp♯≡ {ℓ₀} {ℓ} (λ k → k p) (λ x q → subst (λ r → ⟨ h r .fst ⟩) (⟨ P ⟩isProp p q) x)

  sepHProp♯ : (P : hProp ℓ₀) → isDense P → (A B : hProp♯ ℓ₀ ℓ) → (⟨ P ⟩ → A ≡ B) → A ≡ B
  sepHProp♯ P d A B k = hProp♯≡ {ℓ₀} {ℓ}
    (λ a → glueSheaf (B .snd) P d λ p → transport (cong (λ X → ⟨ X .fst ⟩) (k p)) a)
    (λ b → glueSheaf (A .snd) P d λ p → transport (cong (λ X → ⟨ X .fst ⟩) (sym (k p))) b)

------------------------------------------------------------------------
-- Sheafification of a type, truncated to a set.

data ♯[_] {ℓ} (ℓ₀ : Level) (X : Type ℓ) : Type (ℓ-max ℓ (ℓ-suc ℓ₀)) where
  η      : X → ♯[ ℓ₀ ] X
  glue   : (P : hProp ℓ₀) → isDense P → (⟨ P ⟩ → ♯[ ℓ₀ ] X) → ♯[ ℓ₀ ] X
  glue-β : (P : hProp ℓ₀) (d : isDense P) (h : ⟨ P ⟩ → ♯[ ℓ₀ ] X) (p : ⟨ P ⟩)
         → glue P d h ≡ h p
  sep    : (P : hProp ℓ₀) → isDense P → (x y : ♯[ ℓ₀ ] X) → (⟨ P ⟩ → x ≡ y) → x ≡ y
  trunc  : isSet (♯[ ℓ₀ ] X)

module _ {ℓ} {ℓ₀ : Level} {X : Type ℓ} where

  isSheaf♯ : isSheaf ℓ₀ (♯[ ℓ₀ ] X)
  isSheaf♯ P d = isoToEquiv (iso (λ x _ → x) (glue P d)
    (λ h → funExt λ p → glue-β P d h p)
    (λ x → sep P d (glue P d (λ _ → x)) x (glue-β P d (λ _ → x)))) .snd

  -- Universal property: maps into a sheaf set extend along η.
  module _ {ℓ'} {Y : Type ℓ'} (setY : isSet Y) (sY : isSheaf ℓ₀ Y) (f : X → Y) where

    ext♯ : ♯[ ℓ₀ ] X → Y
    ext♯ (η x) = f x
    ext♯ (glue P d h) = glueSheaf sY P d (λ p → ext♯ (h p))
    ext♯ (glue-β P d h p i) = glueSheaf-β sY P d (λ p → ext♯ (h p)) p i
    ext♯ (sep P d x y k i) = sepSheaf sY P d (ext♯ x) (ext♯ y) (λ p j → ext♯ (k p j)) i
    ext♯ (trunc x y p q i j) = setY (ext♯ x) (ext♯ y) (cong ext♯ p) (cong ext♯ q) i j

  -- The sheafification of a proposition is a proposition.
  isProp♯ : isProp X → isProp (♯[ ℓ₀ ] X)
  isProp♯ pX = go
    where
    goη : (a : X) (y : ♯[ ℓ₀ ] X) → η a ≡ y
    goη a (η b) = cong η (pX a b)
    goη a (glue P d k) = sep P d (η a) (glue P d k) λ p → goη a (k p) ∙ sym (glue-β P d k p)
    goη a (glue-β P d k p i) =
      isProp→PathP (λ i → trunc (η a) (glue-β P d k p i))
        (sep P d (η a) (glue P d k) λ p → goη a (k p) ∙ sym (glue-β P d k p)) (goη a (k p)) i
    goη a (sep P d x y k i) = isProp→PathP (λ i → trunc (η a) (sep P d x y k i)) (goη a x) (goη a y) i
    goη a (trunc x y p q i j) =
      isProp→SquareP (λ i j → trunc (η a) (trunc x y p q i j))
        (λ _ → goη a x) (λ _ → goη a y) (cong (goη a) p) (cong (goη a) q) i j
    go : (x y : ♯[ ℓ₀ ] X) → x ≡ y
    go (η a) = goη a
    go (glue P d h) y = sep P d (glue P d h) y λ p → glue-β P d h p ∙ go (h p) y
    go (glue-β P d h p i) y =
      isProp→PathP (λ i → isPropΠ λ y → trunc (glue-β P d h p i) y)
        (λ y → sep P d (glue P d h) y λ p → glue-β P d h p ∙ go (h p) y) (go (h p)) i y
    go (sep P d a b k i) y =
      isProp→PathP (λ i → isPropΠ λ y → trunc (sep P d a b k i) y) (go a) (go b) i y
    go (trunc a b p q i j) y =
      isProp→SquareP (λ i j → isPropΠ λ y → trunc (trunc a b p q i j) y)
        (λ _ → go a) (λ _ → go b) (cong go p) (cong go q) i j y

------------------------------------------------------------------------
-- The sheafified truncation: the existential of the sheaf logic.

∥_∥♯[_] : ∀ {ℓ} (X : Type ℓ) (ℓ₀ : Level) → Type (ℓ-max ℓ (ℓ-suc ℓ₀))
∥ X ∥♯[ ℓ₀ ] = ♯[ ℓ₀ ] ∥ X ∥₁

∣_∣♯ : ∀ {ℓ} {ℓ₀ : Level} {X : Type ℓ} → X → ∥ X ∥♯[ ℓ₀ ]
∣ x ∣♯ = η ∣ x ∣₁

∥_∥♯ₚ[_] : ∀ {ℓ} (X : Type ℓ) (ℓ₀ : Level) → hProp (ℓ-max ℓ (ℓ-suc ℓ₀))
∥ X ∥♯ₚ[ ℓ₀ ] = ∥ X ∥♯[ ℓ₀ ] , isProp♯ squash₁

isSheaf∥∥♯ : ∀ {ℓ} {ℓ₀ : Level} (X : Type ℓ) → isSheaf ℓ₀ ∥ X ∥♯[ ℓ₀ ]
isSheaf∥∥♯ X = isSheaf♯

rec♯ : ∀ {ℓ ℓ'} {ℓ₀ : Level} {X : Type ℓ} (Q : hProp ℓ') → isSheaf ℓ₀ ⟨ Q ⟩
     → (X → ⟨ Q ⟩) → ∥ X ∥♯[ ℓ₀ ] → ⟨ Q ⟩
rec♯ Q sQ f = ext♯ (isProp→isSet ⟨ Q ⟩isProp) sQ (rec₁ ⟨ Q ⟩isProp f)

bind♯ : ∀ {ℓ ℓ'} {ℓ₀ : Level} {X : Type ℓ} {Y : Type ℓ'}
      → ∥ X ∥♯[ ℓ₀ ] → (X → ∥ Y ∥♯[ ℓ₀ ]) → ∥ Y ∥♯[ ℓ₀ ]
bind♯ {Y = Y} t f = rec♯ ∥ Y ∥♯ₚ[ _ ] (isSheaf∥∥♯ Y) f t

map♯ : ∀ {ℓ ℓ'} {ℓ₀ : Level} {X : Type ℓ} {Y : Type ℓ'}
     → (X → Y) → ∥ X ∥♯[ ℓ₀ ] → ∥ Y ∥♯[ ℓ₀ ]
map♯ f t = bind♯ t λ x → ∣ f x ∣♯

-- One direction needs no axiom: the sheafified truncation gives ¬ ¬ ∥ X ∥₁.
∥∥♯→¬¬ : ∀ {ℓ} {ℓ₀ : Level} {X : Type ℓ} → ∥ X ∥♯[ ℓ₀ ] → ⟨ ¬ ¬ (∥ X ∥₁ , squash₁) ⟩
∥∥♯→¬¬ {X = X} = rec♯ (¬ ¬ (∥ X ∥₁ , squash₁)) (sheaf¬ (¬ (∥ X ∥₁ , squash₁)))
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
  infix  7 ¬♯_

  _∧♯_ : Ω♯ ℓ → Ω♯ ℓ → Ω♯ ℓ
  A ∧♯ B = (A .fst ⊓ B .fst) , sheaf⊓ (A .fst) (B .fst) (A .snd) (B .snd)

  _∨♯_ : Ω♯ ℓ → Ω♯ ℓ → Ω♯ ℓ
  A ∨♯ B = ∥ ⟨ A .fst ⟩ ⊎ ⟨ B .fst ⟩ ∥♯ₚ[ ℓ ] , isSheaf∥∥♯ _

  _⇒♯_ : Ω♯ ℓ → Ω♯ ℓ → Ω♯ ℓ
  A ⇒♯ B = (A .fst ⇒ B .fst) , isSheafΠ (λ _ → B .snd)

  ⊥♯ : Ω♯ ℓ
  ⊥♯ = ⊥ , sheaf⊥

  ¬♯_ : Ω♯ ℓ → Ω♯ ℓ
  ¬♯ A = A ⇒♯ ⊥♯

  ∃♯ : {X : Type (ℓ-suc ℓ)} → (X → Ω♯ ℓ) → Ω♯ ℓ
  ∃♯ {X} F = ∥ Σ[ x ∶ X ] ⟨ F x .fst ⟩ ∥♯ₚ[ ℓ ] , isSheaf∥∥♯ _

  ∀♯ : {X : Type (ℓ-suc ℓ)} → (X → Ω♯ ℓ) → Ω♯ ℓ
  ∀♯ {X} F = (((x : X) → ⟨ F x .fst ⟩) , isPropΠ λ x → ⟨ F x .fst ⟩isProp) ,
             isSheafΠ (λ x → F x .snd)
