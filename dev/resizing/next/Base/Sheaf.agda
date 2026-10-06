{-# OPTIONS --cubical --safe --guardedness #-}
module Base.Sheaf where

open import Base.Prelude

open import Cubical.Foundations.Prelude using ( funExt⁻ )
open import Cubical.Functions.Logic using ( ∥_∥ₚ )
open import Cubical.Foundations.HLevels
  using ( isPropΠ2; isPropΠ3; isSetΣ; inhProp→isContr; Π-contractDom )
open import Cubical.Foundations.Equiv
  using ( isEquiv; isPropIsEquiv; invIsEq; secIsEq; compEquiv; equivΠCod; propBiimpl→Equiv )
open import Cubical.Functions.Embedding using ( isEquiv→isEmbedding; isEmbedding→Inj )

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
      → isNull ℓ₀ (∀[ a ∶ A ] Q a)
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
    (∀[ p ∶ ⟨ P ⟩ ] h p .fst) ,
    nullΠ ℓ₀ (λ p → h p .fst) (λ p → h p .snd)

  glueHProp♯-β : (P : hProp ℓ₀) (d : isDense P) (h : ⟨ P ⟩ → hProp♯ ℓ₀ ℓ) (p : ⟨ P ⟩)
               → glueHProp♯ P d h ≡ h p
  glueHProp♯-β P d h p = hProp♯≡ {ℓ₀} {ℓ} (equivFun e) (invEq e)
    where
    e : ((q : ⟨ P ⟩) → ⟨ h q ⟩♯) ≃ ⟨ h p ⟩♯
    e = Π-contractDom (inhProp→isContr p ⟨ P ⟩isProp)

  sepHProp♯ : (P : hProp ℓ₀) → isDense P → (A B : hProp♯ ℓ₀ ℓ) → (⟨ P ⟩ → A ≡ B) → A ≡ B
  sepHProp♯ P d A B k = hProp♯≡ {ℓ₀} {ℓ}
    (λ a → B .snd P d λ p → subst ⟨_⟩♯ (k p) a)
    (λ b → A .snd P d λ p → subst ⟨_⟩♯ (sym (k p)) b)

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
  glueSheaf-β P d h p = funExt⁻ (secIsEq (s P d) h) p

  sepSheaf : (P : hProp ℓ₀) → isDense P → (a b : Y) → (⟨ P ⟩ → a ≡ b) → a ≡ b
  sepSheaf P d a b k = isEmbedding→Inj (isEquiv→isEmbedding (s P d)) a b (funExt k)

isSheafΠ : ∀ {ℓ ℓ'} {ℓ₀ : Level} {A : Type ℓ'} {B : A → Type ℓ}
         → ((a : A) → isSheaf ℓ₀ (B a)) → isSheaf ℓ₀ ((a : A) → B a)
isSheafΠ {B = B} s P d =
  compEquiv (equivΠCod λ a → _ , s a P d) (isoToEquiv swap) .snd
  where
  swap : Iso ((a : _) → ⟨ P ⟩ → B a) (⟨ P ⟩ → (a : _) → B a)
  swap = iso (λ h p a → h a p) (λ h a p → h p a) (λ _ → refl) (λ _ → refl)

------------------------------------------------------------------------
-- A proposition is null exactly when it is a sheaf.

null→isSheaf : ∀ {ℓ} {ℓ₀ : Level} (Q : hProp ℓ) → isNull ℓ₀ Q → isSheaf ℓ₀ ⟨ Q ⟩
null→isSheaf Q n P d =
  propBiimpl→Equiv ⟨ Q ⟩isProp ⟨ P ⇒ Q ⟩isProp (λ q _ → q) (n P d) .snd

isSheaf→null : ∀ {ℓ} {ℓ₀ : Level} (Q : hProp ℓ) → isSheaf ℓ₀ ⟨ Q ⟩ → isNull ℓ₀ Q
isSheaf→null Q s = glueSheaf s

------------------------------------------------------------------------
-- The sheaf existential: the propositional truncation, closed under
-- gluing along small dense propositions.

data ∥_∥♯[_] {ℓ} (X : Type ℓ) (ℓ₀ : Level) : Type (ℓ-max ℓ (ℓ-suc ℓ₀)) where
  ∣_∣♯    : X → ∥ X ∥♯[ ℓ₀ ]
  squash♯ : isProp ∥ X ∥♯[ ℓ₀ ]
  dense♯  : (P : hProp ℓ₀) → isDense P → (⟨ P ⟩ → ∥ X ∥♯[ ℓ₀ ]) → ∥ X ∥♯[ ℓ₀ ]

∥_∥♯ₚ[_] : ∀ {ℓ} (X : Type ℓ) (ℓ₀ : Level) → hProp (ℓ-max ℓ (ℓ-suc ℓ₀))
∥ X ∥♯ₚ[ ℓ₀ ] = ∥ X ∥♯[ ℓ₀ ] , squash♯

isNull∥∥♯ : ∀ {ℓ} {ℓ₀ : Level} (X : Type ℓ) → isNull ℓ₀ ∥ X ∥♯ₚ[ ℓ₀ ]
isNull∥∥♯ X = dense♯

rec♯ : ∀ {ℓ ℓ'} {ℓ₀ : Level} {X : Type ℓ} (Q : hProp ℓ') → isNull ℓ₀ Q
     → (X → ⟨ Q ⟩) → ∥ X ∥♯[ ℓ₀ ] → ⟨ Q ⟩
rec♯ Q nQ f ∣ x ∣♯ = f x
rec♯ Q nQ f (squash♯ a b i) = ⟨ Q ⟩isProp (rec♯ Q nQ f a) (rec♯ Q nQ f b) i
rec♯ Q nQ f (dense♯ P d h) = nQ P d λ p → rec♯ Q nQ f (h p)

bind♯ : ∀ {ℓ ℓ'} {ℓ₀ : Level} {X : Type ℓ} {Y : Type ℓ'}
      → ∥ X ∥♯[ ℓ₀ ] → (X → ∥ Y ∥♯[ ℓ₀ ]) → ∥ Y ∥♯[ ℓ₀ ]
bind♯ {Y = Y} t f = rec♯ ∥ Y ∥♯ₚ[ _ ] (isNull∥∥♯ Y) f t

map♯ : ∀ {ℓ ℓ'} {ℓ₀ : Level} {X : Type ℓ} {Y : Type ℓ'}
     → (X → Y) → ∥ X ∥♯[ ℓ₀ ] → ∥ Y ∥♯[ ℓ₀ ]
map♯ f t = bind♯ t λ x → ∣ f x ∣♯

-- One direction needs no axiom: the sheaf existential gives ¬ ¬ ∥ X ∥₁.
∥∥♯→¬¬ : ∀ {ℓ} {ℓ₀ : Level} {X : Type ℓ} → ∥ X ∥♯[ ℓ₀ ] → isDense ∥ X ∥ₚ
∥∥♯→¬¬ {X = X} = rec♯ (¬ ¬ ∥ X ∥ₚ) (null¬ _ (¬ ∥ X ∥ₚ))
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
  ∀♯[]-syntax {X} F = (∀[ x ∶ X ] F x .fst) ,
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
