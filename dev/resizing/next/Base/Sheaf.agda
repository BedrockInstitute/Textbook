{-# OPTIONS --cubical --safe --guardedness #-}
module Base.Sheaf where

open import Base.Prelude

open import Cubical.Foundations.Prelude using ( isProp→PathP )
open import Cubical.Foundations.Path using ( isProp→SquareP )
open import Cubical.Foundations.HLevels using ( isPropΠ2; isPropΠ3; isSetΣ )
open import Cubical.Foundations.Equiv
  using ( isEquiv; isPropIsEquiv; invIsEq; secIsEq; retIsEq )

------------------------------------------------------------------------
-- Dense propositions: those that cannot be refuted.

isDense : ∀ {ℓ} → hProp ℓ → Type ℓ
isDense P = ⟨ ¬ ¬ P ⟩

------------------------------------------------------------------------
-- Null propositions: whatever follows from a small dense hypothesis holds.

isNull : ∀ {ℓ} (ℓ₀ : Level) → hProp ℓ → Type (ℓ-max ℓ (ℓ-suc ℓ₀))
isNull ℓ₀ Q = (P : hProp ℓ₀) → isDense P → (⟨ P ⟩ → ⟨ Q ⟩) → ⟨ Q ⟩

isPropIsNull : ∀ {ℓ} (ℓ₀ : Level) (Q : hProp ℓ) → isProp (isNull ℓ₀ Q)
isPropIsNull ℓ₀ Q = isPropΠ3 λ _ _ _ → ⟨ Q ⟩isProp

hProp♯ : (ℓ₀ ℓ : Level) → Type (ℓ-max (ℓ-suc ℓ) (ℓ-suc ℓ₀))
hProp♯ ℓ₀ ℓ = Σ[ Q ∶ hProp (ℓ-max ℓ₀ ℓ) ] isNull ℓ₀ Q

-- perf: stated on the unfolded Σ so that both levels are inferable (I-2).
⟨_⟩♯ : ∀ {ℓ₀ ℓ} → Σ[ Q ∶ hProp ℓ ] isNull ℓ₀ Q → Type ℓ
⟨ A ⟩♯ = ⟨ A .fst ⟩

isSetHProp♯ : (ℓ₀ ℓ : Level) → isSet (hProp♯ ℓ₀ ℓ)
isSetHProp♯ ℓ₀ ℓ = isSetΣ isSetHProp λ Q → isProp→isSet (isPropIsNull ℓ₀ Q)

hProp♯≡ : ∀ {ℓ₀ ℓ} {A B : hProp♯ ℓ₀ ℓ}
        → (⟨ A ⟩♯ → ⟨ B ⟩♯) → (⟨ B ⟩♯ → ⟨ A ⟩♯) → A ≡ B
hProp♯≡ {ℓ₀} f g = Σ≡Prop (isPropIsNull ℓ₀) (⇔toPath f g)

stable→null : ∀ {ℓ} (ℓ₀ : Level) (Q : hProp ℓ) → (⟨ ¬ ¬ Q ⟩ → ⟨ Q ⟩) → isNull ℓ₀ Q
stable→null ℓ₀ Q st P d f = st λ nq → d λ p → nq (f p)

nullΠ : ∀ {ℓ ℓ'} (ℓ₀ : Level) {A : Type ℓ'} (Q : A → hProp ℓ)
      → ((a : A) → isNull ℓ₀ (Q a))
      → isNull ℓ₀ (((a : A) → ⟨ Q a ⟩) , isPropΠ λ a → ⟨ Q a ⟩isProp)
nullΠ ℓ₀ Q n P d f a = n a P d λ p → f p a

null∧ : ∀ {ℓ ℓ'} (ℓ₀ : Level) (Q : hProp ℓ) (R : hProp ℓ')
      → isNull ℓ₀ Q → isNull ℓ₀ R → isNull ℓ₀ (Q ∧ R)
null∧ ℓ₀ Q R nQ nR P d f = nQ P d (λ p → f p .fst) , nR P d (λ p → f p .snd)

null⇒ : ∀ {ℓ ℓ'} (ℓ₀ : Level) (Q : hProp ℓ) (R : hProp ℓ')
      → isNull ℓ₀ R → isNull ℓ₀ (Q ⇒ R)
null⇒ ℓ₀ Q R nR P d f q = nR P d λ p → f p q

null⊤ : ∀ {ℓ} (ℓ₀ : Level) → isNull ℓ₀ (⊤ {ℓ})
null⊤ ℓ₀ P d f = tt*

null⊥ : ∀ {ℓ} (ℓ₀ : Level) → isNull ℓ₀ (⊥ {ℓ})
null⊥ ℓ₀ P d f = ⊥₀-rec (d λ p → ⊥*-rec (f p))

null¬ : ∀ {ℓ} (ℓ₀ : Level) (Q : hProp ℓ) → isNull ℓ₀ (¬ Q)
null¬ ℓ₀ Q P d f q = d λ p → f p q

-- The null propositions themselves can be glued: they form a sheaf of
-- truth values.
module _ {ℓ₀ ℓ : Level} where

  glueHProp♯ : (P : hProp ℓ₀) → isDense P → (⟨ P ⟩ → hProp♯ ℓ₀ ℓ) → hProp♯ ℓ₀ ℓ
  glueHProp♯ P d h =
    (((p : ⟨ P ⟩) → ⟨ h p ⟩♯) , isPropΠ λ p → ⟨ h p .fst ⟩isProp) ,
    nullΠ ℓ₀ (λ p → h p .fst) (λ p → h p .snd)

  glueHProp♯-β : (P : hProp ℓ₀) (d : isDense P) (h : ⟨ P ⟩ → hProp♯ ℓ₀ ℓ) (p : ⟨ P ⟩)
               → glueHProp♯ P d h ≡ h p
  glueHProp♯-β P d h p =
    hProp♯≡ {ℓ₀} {ℓ} (λ k → k p) (λ x q → subst (λ r → ⟨ h r ⟩♯) (⟨ P ⟩isProp p q) x)

  sepHProp♯ : (P : hProp ℓ₀) → isDense P → (A B : hProp♯ ℓ₀ ℓ) → (⟨ P ⟩ → A ≡ B) → A ≡ B
  sepHProp♯ P d A B k = hProp♯≡ {ℓ₀} {ℓ}
    (λ a → B .snd P d λ p → transport (cong (λ X → ⟨ X ⟩♯) (k p)) a)
    (λ b → A .snd P d λ p → transport (cong (λ X → ⟨ X ⟩♯) (sym (k p))) b)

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
-- A proposition is null exactly when it is a sheaf.

null→isSheaf : ∀ {ℓ} {ℓ₀ : Level} (Q : hProp ℓ) → isNull ℓ₀ Q → isSheaf ℓ₀ ⟨ Q ⟩
null→isSheaf Q n P d = isoToEquiv (iso (λ q _ → q) (n P d)
  (λ h → funExt λ _ → ⟨ Q ⟩isProp _ _) (λ _ → ⟨ Q ⟩isProp _ _)) .snd

isSheaf→null : ∀ {ℓ} {ℓ₀ : Level} (Q : hProp ℓ) → isSheaf ℓ₀ ⟨ Q ⟩ → isNull ℓ₀ Q
isSheaf→null Q s = glueSheaf s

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

isNull∥∥♯ : ∀ {ℓ} {ℓ₀ : Level} (X : Type ℓ) → isNull ℓ₀ ∥ X ∥♯ₚ[ ℓ₀ ]
isNull∥∥♯ X = glue

rec♯ : ∀ {ℓ ℓ'} {ℓ₀ : Level} {X : Type ℓ} (Q : hProp ℓ') → isNull ℓ₀ Q
     → (X → ⟨ Q ⟩) → ∥ X ∥♯[ ℓ₀ ] → ⟨ Q ⟩
rec♯ Q nQ f = ext♯ (isProp→isSet ⟨ Q ⟩isProp) (null→isSheaf Q nQ) (rec₁ ⟨ Q ⟩isProp f)

bind♯ : ∀ {ℓ ℓ'} {ℓ₀ : Level} {X : Type ℓ} {Y : Type ℓ'}
      → ∥ X ∥♯[ ℓ₀ ] → (X → ∥ Y ∥♯[ ℓ₀ ]) → ∥ Y ∥♯[ ℓ₀ ]
bind♯ {Y = Y} t f = rec♯ ∥ Y ∥♯ₚ[ _ ] (isNull∥∥♯ Y) f t

map♯ : ∀ {ℓ ℓ'} {ℓ₀ : Level} {X : Type ℓ} {Y : Type ℓ'}
     → (X → Y) → ∥ X ∥♯[ ℓ₀ ] → ∥ Y ∥♯[ ℓ₀ ]
map♯ f t = bind♯ t λ x → ∣ f x ∣♯

-- One direction needs no axiom: the sheafified truncation gives ¬ ¬ ∥ X ∥₁.
∥∥♯→¬¬ : ∀ {ℓ} {ℓ₀ : Level} {X : Type ℓ} → ∥ X ∥♯[ ℓ₀ ] → ⟨ ¬ ¬ (∥ X ∥₁ , squash₁) ⟩
∥∥♯→¬¬ {X = X} = rec♯ (¬ ¬ (∥ X ∥₁ , squash₁)) (null¬ _ (¬ (∥ X ∥₁ , squash₁)))
  λ x nx → nx ∣ x ∣₁

------------------------------------------------------------------------
-- The truth values of the sheaf logic at the levels used for set theory:
-- dense propositions are small (level ℓ), truth values live at level ℓ+1.

Ω♯ : (ℓ : Level) → Type (ℓ-suc (ℓ-suc ℓ))
Ω♯ ℓ = hProp♯ ℓ (ℓ-suc ℓ)

module Connectives {ℓ : Level} where

  infixr 12 _∧♯_ _∨♯_
  infixr 10 _⇒♯_
  infix  13 ¬♯_
  infix  2 ∀♯[]-syntax ∀♯[∶]-syntax ∃♯[]-syntax ∃♯[∶]-syntax

  ⊤♯ : Ω♯ ℓ
  ⊤♯ = ⊤ , null⊤ ℓ

  ⊥♯ : Ω♯ ℓ
  ⊥♯ = ⊥ , null⊥ ℓ

  _∧♯_ : Ω♯ ℓ → Ω♯ ℓ → Ω♯ ℓ
  A ∧♯ B = (A .fst ∧ B .fst) , null∧ ℓ (A .fst) (B .fst) (A .snd) (B .snd)

  _∨♯_ : Ω♯ ℓ → Ω♯ ℓ → Ω♯ ℓ
  A ∨♯ B = ∥ ⟨ A ⟩♯ ⊎ ⟨ B ⟩♯ ∥♯ₚ[ ℓ ] , isNull∥∥♯ _

  _⇒♯_ : Ω♯ ℓ → Ω♯ ℓ → Ω♯ ℓ
  A ⇒♯ B = (A .fst ⇒ B .fst) , null⇒ ℓ (A .fst) (B .fst) (B .snd)

  ¬♯_ : Ω♯ ℓ → Ω♯ ℓ
  ¬♯ A = A ⇒♯ ⊥♯

  -- Quantifiers range over types at the level of the sets (ℓ-suc ℓ).
  ∀♯[]-syntax : {X : Type (ℓ-suc ℓ)} → (X → Ω♯ ℓ) → Ω♯ ℓ
  ∀♯[]-syntax {X} F = (((x : X) → ⟨ F x ⟩♯) , isPropΠ λ x → ⟨ F x .fst ⟩isProp) ,
                      nullΠ ℓ (λ x → F x .fst) (λ x → F x .snd)

  ∀♯[∶]-syntax : {X : Type (ℓ-suc ℓ)} → (X → Ω♯ ℓ) → Ω♯ ℓ
  ∀♯[∶]-syntax = ∀♯[]-syntax

  ∃♯[]-syntax : {X : Type (ℓ-suc ℓ)} → (X → Ω♯ ℓ) → Ω♯ ℓ
  ∃♯[]-syntax {X} F = ∥ Σ[ x ∶ X ] ⟨ F x ⟩♯ ∥♯ₚ[ ℓ ] , isNull∥∥♯ _

  ∃♯[∶]-syntax : {X : Type (ℓ-suc ℓ)} → (X → Ω♯ ℓ) → Ω♯ ℓ
  ∃♯[∶]-syntax = ∃♯[]-syntax

  syntax ∀♯[]-syntax (λ x → P) = ∀♯[ x ] P
  syntax ∀♯[∶]-syntax {X = X} (λ x → P) = ∀♯[ x ∶ X ] P
  syntax ∃♯[]-syntax (λ x → P) = ∃♯[ x ] P
  syntax ∃♯[∶]-syntax {X = X} (λ x → P) = ∃♯[ x ∶ X ] P
